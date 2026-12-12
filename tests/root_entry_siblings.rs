//! The root entry has no siblings: a path never finds an entry that `walk`
//! doesn't show.

use cfb::{CompoundFile, Version};
use std::convert::TryInto;
use std::io::{Cursor, Read, Write};

const NO_STREAM: u32 = 0xffff_ffff;

fn u32_at(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

fn set_u32(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// The file offset of directory entry `stream_id`, for a directory in one
/// sector.
fn dir_entry(bytes: &[u8], stream_id: u32) -> usize {
    (u32_at(bytes, 48) as usize + 1) * 512 + 128 * stream_id as usize
}

/// A version 3 file whose root storage holds `/a` (bytes of 0x11), and
/// whose root entry has a right sibling: another entry named `a` (bytes of
/// 0x22).
fn file_with_root_sibling() -> Vec<u8> {
    let mut comp = CompoundFile::create_with_version(
        Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    for (name, byte) in [("/a", 0x11), ("/b", 0x22)] {
        let mut stream = comp.create_stream(name).unwrap();
        stream.write_all(&[byte; 100]).unwrap();
        stream.flush().unwrap();
    }
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();

    // Entries 1 and 2 are /a and /b. Make /a the root storage's only
    // entry, hang /b off the root entry instead, and rename it to "a".
    for stream_id in [1, 2] {
        let entry = dir_entry(&bytes, stream_id);
        set_u32(&mut bytes, entry + 68, NO_STREAM);
        set_u32(&mut bytes, entry + 72, NO_STREAM);
    }
    let root = dir_entry(&bytes, 0);
    set_u32(&mut bytes, root + 76, 1);
    set_u32(&mut bytes, root + 72, 2);
    let b = dir_entry(&bytes, 2);
    assert_eq!(&bytes[b..b + 2], b"b\0");
    bytes[b] = b'a';
    bytes
}

fn read_stream<F: Read + std::io::Seek>(
    comp: &mut CompoundFile<F>,
    path: &str,
) -> Vec<u8> {
    let mut data = Vec::new();
    comp.open_stream(path).unwrap().read_to_end(&mut data).unwrap();
    data
}

#[test]
fn a_root_entry_with_a_sibling() {
    let bytes = file_with_root_sibling();
    assert_eq!(
        CompoundFile::open_strict(Cursor::new(bytes.clone()))
            .unwrap_err()
            .to_string(),
        "Malformed directory (root entry has siblings (left none, right 2))"
    );

    // Permissive ignores the sibling, as `walk` does: the path finds the
    // entry `walk` shows.
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    let paths: Vec<_> = comp
        .walk()
        .map(|entry| entry.path().to_str().unwrap().to_string())
        .collect();
    assert_eq!(paths, ["/", "/a"]);
    assert_eq!(read_stream(&mut comp, "/a"), vec![0x11; 100]);

    // A change to the root entry (here, the mini stream growing) writes it
    // without the sibling.
    let mut stream = comp.create_stream("/c").unwrap();
    stream.write_all(&[0x33; 100]).unwrap();
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();
    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(read_stream(&mut comp, "/a"), vec![0x11; 100]);
    assert_eq!(read_stream(&mut comp, "/c"), vec![0x33; 100]);
}

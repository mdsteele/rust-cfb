//! The mini stream must not share sectors with the directory or with a
//! stream (https://github.com/mdsteele/rust-cfb/issues/111).

use cfb::{CompoundFile, Version};
use std::convert::TryInto;
use std::io::{Cursor, Read, Seek, SeekFrom, Write};

fn u32_at(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

/// The file offset of directory entry `index` in a version 3 file whose
/// directory fits in its first sector.
fn dir_entry(bytes: &[u8], index: usize) -> usize {
    ((u32_at(bytes, 48) as usize + 1) * 512) + index * 128
}

/// A version 3 file with stream `/Large` of 4608 bytes and `/Small` of 200
/// bytes, as in the issue.
fn file() -> Vec<u8> {
    let mut comp = CompoundFile::create_with_version(
        Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    for (name, len, byte) in [("/Large", 4608, 0x4c), ("/Small", 200, 0x53)] {
        let mut stream = comp.create_stream(name).unwrap();
        stream.write_all(&vec![byte; len]).unwrap();
        stream.flush().unwrap();
    }
    comp.flush().unwrap();
    comp.into_inner().into_inner()
}

/// Points the mini stream (the root entry's chain) at `sector`.
fn set_mini_stream_start(bytes: &mut [u8], sector: u32) {
    let root = dir_entry(bytes, 0);
    bytes[root + 116..root + 120].copy_from_slice(&sector.to_le_bytes());
}

/// The start sector of the stream named `name`.
fn start_sector(bytes: &[u8], name: &str) -> u32 {
    let utf16: Vec<u8> =
        name.encode_utf16().flat_map(|unit| unit.to_le_bytes()).collect();
    let entry = (0..4)
        .map(|index| dir_entry(bytes, index))
        .find(|&entry| bytes[entry..].starts_with(&utf16))
        .unwrap();
    u32_at(bytes, entry + 116)
}

fn strict_error(bytes: &[u8]) -> String {
    CompoundFile::open_strict(Cursor::new(bytes.to_vec()))
        .unwrap_err()
        .to_string()
}

fn read(comp: &mut CompoundFile<Cursor<Vec<u8>>>, name: &str) -> Vec<u8> {
    let mut data = Vec::new();
    comp.open_stream(name).unwrap().read_to_end(&mut data).unwrap();
    data
}

#[test]
fn a_mini_stream_in_the_directory() {
    let mut bytes = file();
    let dir_sector = u32_at(&bytes, 48);
    set_mini_stream_start(&mut bytes, dir_sector);
    assert_eq!(
        strict_error(&bytes),
        format!(
            "The mini stream uses sector {}, which the directory also uses",
            dir_sector
        )
    );

    let refusal = format!(
        "Cannot change streams shorter than 4096 bytes, because the mini \
         stream uses sector {}, which the directory also uses",
        dir_sector
    );
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    // Small streams read what the mini stream holds, but can't be changed.
    assert_eq!(read(&mut comp, "/Small").len(), 200);
    let mut stream = comp.open_stream("/Small").unwrap();
    stream.write_all(&[1; 10]).unwrap();
    assert_eq!(stream.flush().unwrap_err().to_string(), refusal);
    drop(stream);
    assert_eq!(comp.remove_stream("/Small").unwrap_err().to_string(), refusal);
    let mut stream = comp.create_stream("/New").unwrap();
    stream.write_all(&[2; 64]).unwrap();
    assert_eq!(stream.flush().unwrap_err().to_string(), refusal);
    drop(stream);
    // Shrinking a large stream into the mini stream is refused before its
    // data is touched.
    let mut stream = comp.open_stream("/Large").unwrap();
    assert_eq!(stream.set_len(64).unwrap_err().to_string(), refusal);
    drop(stream);
    assert_eq!(read(&mut comp, "/Large"), vec![0x4c; 4608]);
    // Large streams can still be changed.
    let mut stream = comp.open_stream("/Large").unwrap();
    stream.seek(SeekFrom::End(0)).unwrap();
    stream.write_all(&[0x4d; 4096]).unwrap();
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();

    let bytes = comp.into_inner().into_inner();
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    let large = read(&mut comp, "/Large");
    assert_eq!(large.len(), 8704);
    assert!(large[..4608].iter().all(|&byte| byte == 0x4c));
    assert!(large[4608..].iter().all(|&byte| byte == 0x4d));
}

#[test]
fn a_mini_stream_in_a_large_stream() {
    let mut bytes = file();
    let large_sector = start_sector(&bytes, "Large");
    set_mini_stream_start(&mut bytes, large_sector);
    assert_eq!(
        strict_error(&bytes),
        format!(
            "Stream \"Large\" uses sector {}, which is already in use",
            large_sector
        )
    );

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    let mut stream = comp.open_stream("/Small").unwrap();
    stream.write_all(&[1; 10]).unwrap();
    assert_eq!(
        stream.flush().unwrap_err().to_string(),
        format!(
            "Cannot change streams shorter than 4096 bytes, because the mini \
             stream uses sector {}, which stream \"Large\" also uses",
            large_sector
        )
    );
    drop(stream);
    assert_eq!(read(&mut comp, "/Large"), vec![0x4c; 4608]);
}

//! A file with more sectors than its FAT sectors hold entries for: the
//! sectors past them can't be described, so they are never handed out,
//! and a change that would need them fails instead of panicking.

use cfb::{CompoundFile, Version};
use std::io::{self, Cursor, Read, Write};

/// Streams "A" and "B" of 8 sectors each, in a version 3 file grown to
/// 140 sectors, while its one FAT sector holds 128 entries.
fn file() -> Vec<u8> {
    let mut comp = CompoundFile::create_with_version(
        Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    comp.create_stream("A").unwrap().write_all(&[0xaa; 4096]).unwrap();
    comp.create_stream("B").unwrap().write_all(&[0xbb; 4096]).unwrap();
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();
    bytes.resize(141 * 512, 0);
    bytes
}

fn read(comp: &mut CompoundFile<Cursor<Vec<u8>>>, name: &str) -> Vec<u8> {
    let mut data = Vec::new();
    comp.open_stream(name).unwrap().read_to_end(&mut data).unwrap();
    data
}

#[test]
fn growing_past_the_fat_fails() {
    let mut comp = CompoundFile::open(Cursor::new(file())).unwrap();
    let error = comp
        .create_stream("C")
        .unwrap()
        .write_all(&[0xcc; 150 * 512])
        .unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("hold only 128 entries"), "{}", error);
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 4096]);
    assert_eq!(read(&mut comp, "B"), vec![0xbb; 4096]);
}

/// Removing a stream frees its sectors, and a new stream that fits in
/// them gets them.
#[test]
fn freed_sectors_are_reused() {
    let mut comp = CompoundFile::open(Cursor::new(file())).unwrap();
    comp.remove_stream("B").unwrap();
    comp.create_stream("C").unwrap().write_all(&[0xcc; 4096]).unwrap();
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 4096]);
    assert_eq!(read(&mut comp, "C"), vec![0xcc; 4096]);
    assert!(!comp.exists("B"));
}

/// The sectors after the streams that the FAT sector holds entries for are
/// free, and a new stream that fits in them is written there.
#[test]
fn free_sectors_the_fat_holds_are_used() {
    let mut comp = CompoundFile::open(Cursor::new(file())).unwrap();
    comp.create_stream("C").unwrap().write_all(&[0xcc; 100 * 512]).unwrap();
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();
    assert_eq!(bytes.len(), 141 * 512, "the file did not grow");

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 4096]);
    assert_eq!(read(&mut comp, "B"), vec![0xbb; 4096]);
    assert_eq!(read(&mut comp, "C"), vec![0xcc; 100 * 512]);
}

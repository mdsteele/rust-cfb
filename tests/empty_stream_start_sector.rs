//! An empty stream has no sectors.  If its directory entry gives a start
//! sector anyway, Strict rejects the file; Permissive ignores it, and changing
//! the stream leaves the other streams alone.

use cfb::{CompoundFile, Version};
use std::convert::TryInto;
use std::io::{Cursor, Read, Write};

type Comp = CompoundFile<Cursor<Vec<u8>>>;

const SECTOR_LEN: usize = 512;

fn u32_at(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

/// A file with `/a` and `/z` of `len` bytes, and between them `/empty`, whose
/// start sector is the one of `/a` plus `offset`.
fn file_with_empty_stream(len: usize, offset: u32) -> Vec<u8> {
    let mut comp = CompoundFile::create_with_version(
        Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    comp.create_stream("/a").unwrap().write_all(&vec![1; len]).unwrap();
    comp.create_stream("/empty").unwrap();
    comp.create_stream("/z").unwrap().write_all(&vec![2; len]).unwrap();
    let mut bytes = comp.into_inner().into_inner();
    let directory = (u32_at(&bytes, 48) as usize + 1) * SECTOR_LEN;
    let start_sector = u32_at(&bytes, directory + 128 + 116) + offset;
    let field = directory + 2 * 128 + 116;
    assert_eq!(u32_at(&bytes, field), 0xffff_fffe);
    bytes[field..field + 4].copy_from_slice(&start_sector.to_le_bytes());
    bytes
}

fn read(comp: &mut Comp, path: &str) -> Vec<u8> {
    let mut data = Vec::new();
    comp.open_stream(path).unwrap().read_to_end(&mut data).unwrap();
    data
}

/// Applies `change` to files with all kinds of start sectors, and checks that
/// `/empty` then holds `expected`, or is gone.
fn check(change: impl Fn(&mut Comp), expected: Option<&[u8]>) {
    for len in [200, 5000] {
        for offset in [0, 1, 4_194_304] {
            let bytes = file_with_empty_stream(len, offset);
            let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
            assert_eq!(read(&mut comp, "/empty"), []);
            change(&mut comp);
            let mut comp =
                CompoundFile::open_strict(comp.into_inner()).unwrap();
            assert_eq!(read(&mut comp, "/a"), vec![1; len]);
            assert_eq!(read(&mut comp, "/z"), vec![2; len]);
            assert_eq!(comp.exists("/empty"), expected.is_some());
            if let Some(expected) = expected {
                assert_eq!(read(&mut comp, "/empty"), expected);
            }
        }
    }
}

#[test]
fn strict_rejects_a_start_sector() {
    for offset in [0, 1, 4_194_304] {
        let bytes = file_with_empty_stream(200, offset);
        let error = CompoundFile::open_strict(Cursor::new(bytes)).unwrap_err();
        assert!(
            error.to_string().contains(&format!(
                "empty stream has start sector {}",
                offset
            )),
            "{}",
            error
        );
    }
}

#[test]
fn remove() {
    check(|comp| comp.remove_stream("/empty").unwrap(), None);
}

#[test]
fn write() {
    for len in [100, 5000] {
        let data = vec![3; len];
        check(
            |comp| {
                let mut stream = comp.open_stream("/empty").unwrap();
                stream.write_all(&data).unwrap();
            },
            Some(&data),
        );
    }
}

#[test]
fn set_len() {
    for len in [100, 5000] {
        check(
            |comp| {
                let mut stream = comp.open_stream("/empty").unwrap();
                stream.set_len(len as u64).unwrap();
            },
            Some(&vec![0; len]),
        );
    }
}

#[test]
fn overwrite() {
    check(
        |comp| {
            comp.create_stream("/empty").unwrap().write_all(&[3]).unwrap();
        },
        Some(&[3]),
    );
}

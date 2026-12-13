//! Strict validation checks every stream's sector chain, so that a file it
//! accepts reads in full.

use cfb::{CompoundFile, Version};
use std::convert::TryInto;
use std::io::{Cursor, Read, Write};

const SECTOR_LEN: usize = 512;

fn u32_at(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

fn set_u32(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// The file offset of directory entry `stream_id`.
fn dir_entry(bytes: &[u8], stream_id: u32) -> usize {
    (u32_at(bytes, 48) as usize + 1) * SECTOR_LEN + 128 * stream_id as usize
}

/// The file offset of FAT entry `index`, for a file with one FAT sector.
fn fat_entry(bytes: &[u8], index: u32) -> usize {
    (u32_at(bytes, 76) as usize + 1) * SECTOR_LEN + 4 * index as usize
}

/// A version 3 file with `/big` (5000 bytes, directory entry 1) and
/// `/small` (100 bytes, in the mini stream, directory entry 2).
fn file_with_streams() -> Vec<u8> {
    let mut comp = CompoundFile::create_with_version(
        Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    for (name, len) in [("/big", 5000), ("/small", 100)] {
        let mut stream = comp.create_stream(name).unwrap();
        stream.write_all(&vec![0xab; len]).unwrap();
        stream.flush().unwrap();
    }
    comp.flush().unwrap();
    comp.into_inner().into_inner()
}

/// Checks that Strict rejects the file with `expected` (numbers that
/// depend on the file's layout replaced by `{}`), and that Permissive opens
/// it, failing to read only `broken`.
fn check(bytes: Vec<u8>, broken: &str, expected: &str) {
    let error = CompoundFile::open_strict(Cursor::new(bytes.clone()))
        .unwrap_err()
        .to_string();
    let mut rest = error.as_str();
    for (i, part) in expected.split("{}").enumerate() {
        if i > 0 {
            rest = rest.trim_start_matches(|c: char| c.is_ascii_digit());
        }
        rest = rest
            .strip_prefix(part)
            .unwrap_or_else(|| panic!("{:?} is not {:?}", error, expected));
    }
    assert!(rest.is_empty(), "{:?} is not {:?}", error, expected);

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    for name in ["/big", "/small"] {
        let mut data = Vec::new();
        let result = comp.open_stream(name).unwrap().read_to_end(&mut data);
        assert_eq!(result.is_err(), name == broken, "{}", name);
    }
}

#[test]
fn a_stream_starting_past_the_fat() {
    let mut bytes = file_with_streams();
    let big = dir_entry(&bytes, 1);
    set_u32(&mut bytes, big + 116, 5000);
    check(
        bytes,
        "/big",
        "stream \"big\" has a broken sector chain (found reference to \
         sector 5000, but FAT has only {} entries)",
    );
}

#[test]
fn a_stream_whose_chain_breaks() {
    let mut bytes = file_with_streams();
    let big = dir_entry(&bytes, 1);
    let second = u32_at(&bytes, fat_entry(&bytes, u32_at(&bytes, big + 116)));
    let entry = fat_entry(&bytes, second);
    // Mark the second sector as a DIFAT sector, which no chain may hold.
    set_u32(&mut bytes, entry, 0xffff_fffc);
    check(
        bytes,
        "/big",
        "malformed FAT (sector {} points to {}, which is a DIFAT sector)",
    );
}

#[test]
fn a_stream_longer_than_its_chain() {
    let mut bytes = file_with_streams();
    let big = dir_entry(&bytes, 1);
    set_u32(&mut bytes, big + 120, 6000);
    check(
        bytes,
        "/big",
        "stream \"big\" is 6000 bytes long, but its sector chain holds \
         only 5120 bytes",
    );
}

#[test]
fn a_mini_stream_starting_past_the_minifat() {
    let mut bytes = file_with_streams();
    let small = dir_entry(&bytes, 2);
    set_u32(&mut bytes, small + 116, 500);
    check(
        bytes,
        "/small",
        "stream \"small\" has a broken sector chain (found reference to \
         mini sector 500, but MiniFAT has only {} entries)",
    );
}

#[test]
fn a_mini_stream_longer_than_its_chain() {
    let mut bytes = file_with_streams();
    let small = dir_entry(&bytes, 2);
    set_u32(&mut bytes, small + 120, 200);
    check(
        bytes,
        "/small",
        "stream \"small\" is 200 bytes long, but its sector chain holds \
         only 128 bytes",
    );
}

/// Checks that Strict rejects the file with `expected`, and that Permissive
/// reads `name` up to its length of `len` bytes.
fn check_long_chain(bytes: Vec<u8>, name: &str, len: usize, expected: &str) {
    let error =
        CompoundFile::open_strict(Cursor::new(bytes.clone())).unwrap_err();
    assert_eq!(error.to_string(), expected);

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    let mut data = Vec::new();
    comp.open_stream(name).unwrap().read_to_end(&mut data).unwrap();
    assert_eq!(data, vec![0xab; len]);
}

#[test]
fn a_stream_shorter_than_its_chain() {
    let mut bytes = file_with_streams();
    let big = dir_entry(&bytes, 1);
    // One byte into the last of its 10 sectors, all of them are needed.
    set_u32(&mut bytes, big + 120, 4609);
    CompoundFile::open_strict(Cursor::new(bytes.clone())).unwrap();
    set_u32(&mut bytes, big + 120, 4608);
    check_long_chain(
        bytes,
        "/big",
        4608,
        "stream \"big\" is 4608 bytes long, but its sector chain is longer \
         than needed (5120 bytes)",
    );
}

#[test]
fn a_mini_stream_shorter_than_its_chain() {
    let mut bytes = file_with_streams();
    let small = dir_entry(&bytes, 2);
    set_u32(&mut bytes, small + 120, 65);
    CompoundFile::open_strict(Cursor::new(bytes.clone())).unwrap();
    set_u32(&mut bytes, small + 120, 64);
    check_long_chain(
        bytes,
        "/small",
        64,
        "stream \"small\" is 64 bytes long, but its sector chain is longer \
         than needed (128 bytes)",
    );
}

#[test]
fn an_empty_stream_with_any_start_sector() {
    // The spec gives an empty stream's start sector no meaning, so Strict
    // accepts any value, not only the usual END_OF_CHAIN, and the stream
    // reads as empty.
    let mut bytes = file_with_streams();
    let small = dir_entry(&bytes, 2);
    set_u32(&mut bytes, small + 116, 4_194_304);
    set_u32(&mut bytes, small + 120, 0);
    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    let mut data = Vec::new();
    comp.open_stream("/small").unwrap().read_to_end(&mut data).unwrap();
    assert!(data.is_empty());
}

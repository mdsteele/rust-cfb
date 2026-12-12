//! The root entry gives the mini stream's length, which its sector chain
//! must hold (https://github.com/mdsteele/rust-cfb/issues/110).

use cfb::{CompoundFile, Version};
use std::convert::TryInto;
use std::io::{Cursor, Read, Write};

fn u32_at(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

/// The file offset of the root entry.
fn root_entry(bytes: &[u8]) -> usize {
    let sector_shift = u16::from_le_bytes([bytes[30], bytes[31]]) as u32;
    ((u32_at(bytes, 48) + 1) << sector_shift) as usize
}

fn set_mini_stream_len(bytes: &mut [u8], len: u32) {
    let root = root_entry(bytes);
    bytes[root + 120..root + 124].copy_from_slice(&len.to_le_bytes());
}

/// A version 3 file (512-byte sectors) with one stream, `len` bytes long.
fn file_with_stream(len: usize) -> Vec<u8> {
    let mut comp = CompoundFile::create_with_version(
        Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    let mut stream = comp.create_stream("/first").unwrap();
    stream.write_all(&vec![0xab; len]).unwrap();
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();
    comp.into_inner().into_inner()
}

fn strict_error(bytes: Vec<u8>) -> String {
    CompoundFile::open_strict(Cursor::new(bytes)).unwrap_err().to_string()
}

/// Under Permissive validation, adds a small stream, and checks that the
/// file then passes Strict validation, with both streams intact.
fn add_small_stream(bytes: Vec<u8>, first_len: usize) -> Vec<u8> {
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    let mut stream = comp.create_stream("/second").unwrap();
    stream.write_all(&[1; 10]).unwrap();
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    let mut data = Vec::new();
    comp.open_stream("/first").unwrap().read_to_end(&mut data).unwrap();
    assert_eq!(data, vec![0xab; first_len]);
    data.clear();
    comp.open_stream("/second").unwrap().read_to_end(&mut data).unwrap();
    assert_eq!(data, vec![1; 10]);
    comp.into_inner().into_inner()
}

#[test]
fn a_mini_stream_without_sectors() {
    let mut bytes = file_with_stream(8192);
    let root = root_entry(&bytes);
    assert_eq!(u32_at(&bytes, root + 116), 0xffff_fffe);
    set_mini_stream_len(&mut bytes, 64_000);
    assert_eq!(
        strict_error(bytes.clone()),
        "Malformed MiniFAT (root entry gives a mini stream of 64000 bytes, \
         but its sector chain holds only 0 bytes)"
    );
    let len = bytes.len();
    let bytes = add_small_stream(bytes, 8192);
    // The mini stream grew by one sector, not by the length claimed.
    assert!(bytes.len() <= len + 2 * 512, "{} bytes", bytes.len());
}

#[test]
fn a_mini_stream_longer_than_its_sectors() {
    let mut bytes = file_with_stream(100);
    // One 512-byte sector holds the mini stream.
    set_mini_stream_len(&mut bytes, 64 * 20);
    assert_eq!(
        strict_error(bytes.clone()),
        "Malformed MiniFAT (root entry gives a mini stream of 1280 bytes, \
         but its sector chain holds only 512 bytes)"
    );
    let len = bytes.len();
    let bytes = add_small_stream(bytes, 100);
    assert_eq!(bytes.len(), len);
}

#[test]
fn a_mini_stream_whose_chain_is_broken() {
    let mut bytes = file_with_stream(8192);
    let root = root_entry(&bytes);
    // A start sector past the end of the FAT, and a length of nearly 4 GiB.
    bytes[root + 116..root + 120].copy_from_slice(&5000u32.to_le_bytes());
    set_mini_stream_len(&mut bytes, 0xffff_ffc0);
    assert_eq!(
        strict_error(bytes.clone()),
        "Malformed MiniFAT (root entry gives a mini stream of 4294967232 \
         bytes, but its sector chain holds only 0 bytes)"
    );
    let len = bytes.len();
    let bytes = add_small_stream(bytes, 8192);
    assert!(bytes.len() <= len + 2 * 512, "{} bytes", bytes.len());
}

#[test]
fn a_mini_stream_whose_chain_loops() {
    // A version 4 file (4096-byte sectors) with a small stream, so that the
    // mini stream has one sector.
    let mut comp = CompoundFile::create_with_version(
        Version::V4,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    let mut stream = comp.create_stream("/small").unwrap();
    stream.write_all(&[1; 100]).unwrap();
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();

    // The mini stream's sector points to itself, and the root entry claims
    // a mini stream of 2^50 bytes: walking the chain as far as that length
    // needs would never end.
    let root = root_entry(&bytes);
    let sector = u32_at(&bytes, root + 116);
    let fat_entry =
        (u32_at(&bytes, 76) as usize + 1) * 4096 + 4 * sector as usize;
    bytes[fat_entry..fat_entry + 4].copy_from_slice(&sector.to_le_bytes());
    bytes[root + 120..root + 128].copy_from_slice(&(1u64 << 50).to_le_bytes());

    let error = strict_error(bytes.clone());
    assert!(
        error.starts_with(
            "Malformed MiniFAT (root entry gives a mini stream of \
             1125899906842624 bytes, but its sector chain holds only"
        ),
        "{}",
        error
    );
    CompoundFile::open(Cursor::new(bytes)).unwrap();
}

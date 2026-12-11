//! A sector a chain runs into is in use, even where the FAT marks it free.

use cfb::{CompoundFile, Version};
use std::convert::TryInto;
use std::io::{Cursor, Read, Write};

const SECTOR_LEN: usize = 512;

fn u32_at(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

/// The file offset of FAT entry `index`, for a file with one FAT sector.
fn fat_entry(bytes: &[u8], index: u32) -> usize {
    let fat_sector = u32_at(bytes, 76) as usize;
    (fat_sector + 1) * SECTOR_LEN + 4 * index as usize
}

/// A version 3 file with one stream, `/first`, of 4096 bytes, whose last
/// sector the FAT marks free.
fn file_with_free_last_sector() -> Vec<u8> {
    let mut comp = CompoundFile::create_with_version(
        Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    let mut stream = comp.create_stream("/first").unwrap();
    stream.write_all(&[0xab; 4096]).unwrap();
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();

    // Walk /first's chain (entry 1 of the directory) to its last sector.
    let dir = (u32_at(&bytes, 48) as usize + 1) * SECTOR_LEN;
    let mut sector = u32_at(&bytes, dir + 128 + 116);
    loop {
        let next = u32_at(&bytes, fat_entry(&bytes, sector));
        if next == 0xffff_fffe {
            break;
        }
        sector = next;
    }
    let entry = fat_entry(&bytes, sector);
    bytes[entry..entry + 4].copy_from_slice(&0xffff_ffffu32.to_le_bytes());
    bytes
}

#[test]
fn a_free_sector_a_chain_runs_into() {
    let bytes = file_with_free_last_sector();
    let error = CompoundFile::open_strict(Cursor::new(bytes.clone()))
        .unwrap_err()
        .to_string();
    assert!(error.ends_with("which is marked free)"), "{}", error);

    // Under Permissive validation, a new stream does not take the sector.
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    let mut stream = comp.create_stream("/second").unwrap();
    stream.write_all(&[1; 4096]).unwrap();
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    let mut data = Vec::new();
    comp.open_stream("/first").unwrap().read_to_end(&mut data).unwrap();
    assert_eq!(data, vec![0xab; 4096]);
    data.clear();
    comp.open_stream("/second").unwrap().read_to_end(&mut data).unwrap();
    assert_eq!(data, vec![1; 4096]);
}

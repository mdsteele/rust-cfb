//! Permissive validation repairs some FAT and MiniFAT entries in memory.
//! Opening and reading write nothing, but the first change to the FAT or
//! MiniFAT writes those repairs too, so that a pointer left in the file
//! can't become valid again once the sector it points at is reused.

use cfb::{CompoundFile, Version};
use std::io::{Cursor, Read, Write};

const END_OF_CHAIN: u32 = 0xffff_fffe;
const FREE_SECTOR: u32 = 0xffff_ffff;

fn read_u32(bytes: &[u8], offset: usize) -> u32 {
    let mut word = [0; 4];
    word.copy_from_slice(&bytes[offset..offset + 4]);
    u32::from_le_bytes(word)
}

fn write_u32(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// The sector length of the file: 512 bytes in version 3, 4096 in 4.
fn sector_len(bytes: &[u8]) -> usize {
    1 << u16::from_le_bytes([bytes[30], bytes[31]])
}

fn num_sectors(bytes: &[u8]) -> u32 {
    (bytes.len() / sector_len(bytes) - 1) as u32
}

fn sector_offset(bytes: &[u8], sector: u32) -> usize {
    (sector as usize + 1) * sector_len(bytes)
}

/// Offset of FAT entry `index`, in the FAT sectors the header lists.
fn fat_offset(bytes: &[u8], index: u32) -> usize {
    let per_sector = (sector_len(bytes) / 4) as u32;
    let fat_sector = read_u32(bytes, 76 + 4 * (index / per_sector) as usize);
    sector_offset(bytes, fat_sector) + 4 * (index % per_sector) as usize
}

/// Offset of MiniFAT entry `index`; the files here have one MiniFAT sector.
fn minifat_offset(bytes: &[u8], index: u32) -> usize {
    sector_offset(bytes, read_u32(bytes, 60)) + 4 * index as usize
}

/// The start sector of stream `name`; the files here have one directory
/// sector.
fn start_sector(bytes: &[u8], name: &str) -> u32 {
    let dir = sector_offset(bytes, read_u32(bytes, 48));
    let utf16: Vec<u8> =
        name.encode_utf16().flat_map(|unit| unit.to_le_bytes()).collect();
    (0..4)
        .map(|id| dir + id * 128)
        .find(|&entry| bytes[entry..entry + utf16.len()] == utf16[..])
        .map(|entry| read_u32(bytes, entry + 116))
        .unwrap()
}

/// The last sector of the chain starting at `start`, following the table
/// whose entry `index` is at `offset(bytes, index)`.
fn last_in_chain(
    bytes: &[u8],
    start: u32,
    offset: fn(&[u8], u32) -> usize,
) -> u32 {
    let mut sector = start;
    while read_u32(bytes, offset(bytes, sector)) != END_OF_CHAIN {
        sector = read_u32(bytes, offset(bytes, sector));
    }
    sector
}

fn create(streams: &[(&str, u8, usize)]) -> Vec<u8> {
    create_version(Version::V3, streams)
}

fn create_version(version: Version, streams: &[(&str, u8, usize)]) -> Vec<u8> {
    let mut comp =
        CompoundFile::create_with_version(version, Cursor::new(Vec::new()))
            .unwrap();
    for &(name, byte, len) in streams {
        comp.create_stream(name).unwrap().write_all(&vec![byte; len]).unwrap();
    }
    comp.flush().unwrap();
    comp.into_inner().into_inner()
}

fn read(comp: &mut CompoundFile<Cursor<Vec<u8>>>, name: &str) -> Vec<u8> {
    let mut data = Vec::new();
    comp.open_stream(name).unwrap().read_to_end(&mut data).unwrap();
    data
}

fn assert_strict_fails(bytes: &[u8], message: &str) {
    match CompoundFile::open_strict(Cursor::new(bytes.to_vec())) {
        Ok(_) => panic!("Strict accepted the file"),
        Err(error) => {
            assert!(error.to_string().contains(message), "{}", error)
        }
    }
}

/// Opens `bytes` under Permissive, checks that reading changes nothing,
/// then applies `change` and returns the file it wrote.
fn change(
    bytes: Vec<u8>,
    change: impl FnOnce(&mut CompoundFile<Cursor<Vec<u8>>>),
) -> Vec<u8> {
    let mut comp = CompoundFile::open(Cursor::new(bytes.clone())).unwrap();
    for entry in comp.walk().collect::<Vec<_>>() {
        if entry.is_stream() {
            read_lossy(&mut comp, &entry.path().to_string_lossy());
        }
    }
    comp.flush().unwrap();
    let comp_bytes = comp.into_inner().into_inner();
    assert_eq!(comp_bytes, bytes, "reading wrote to the file");

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    change(&mut comp);
    comp.flush().unwrap();
    comp.into_inner().into_inner()
}

/// A stream whose last FAT entry points past the end of the file is cut
/// there. A new stream then gets that sector: without the repair written,
/// the old pointer would take the sector from the new stream on the next
/// open, and the new stream would lose its data.
#[test]
fn fat_pointer_past_the_end_of_the_file() {
    fat_pointer_past_the_end(Version::V3, 0);
    fat_pointer_past_the_end(Version::V4, 0);
    // A stream of 130 sectors first puts "A" and the pointer in the second
    // FAT sector.
    fat_pointer_past_the_end(Version::V3, 130);
}

fn fat_pointer_past_the_end(version: Version, filler_sectors: usize) {
    let len = version.sector_len();
    let mut streams = vec![("A", 0xaa, 8 * len)];
    if filler_sectors > 0 {
        streams.insert(0, ("Filler", 0xff, filler_sectors * len));
    }
    let mut bytes = create_version(version, &streams);
    let last = last_in_chain(&bytes, start_sector(&bytes, "A"), fat_offset);
    // The second sector a new stream will get.
    let target = num_sectors(&bytes) + 1;
    assert!(filler_sectors == 0 || last >= 128, "in the second FAT sector");
    let offset = fat_offset(&bytes, last);
    write_u32(&mut bytes, offset, target);
    assert_strict_fails(&bytes, "points to");

    let bytes = change(bytes, |comp| {
        assert_eq!(read(comp, "A"), vec![0xaa; 8 * len]);
        let mut stream = comp.create_stream("C").unwrap();
        stream.write_all(&vec![0xcc; 9 * len]).unwrap();
    });

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 8 * len], "{:?}", version);
    assert_eq!(read(&mut comp, "C"), vec![0xcc; 9 * len], "{:?}", version);
}

/// The same for a pointer in the MiniFAT, and a new small stream.
#[test]
fn minifat_pointer_past_the_end_of_the_mini_stream() {
    let mut bytes = create(&[("A", 0xaa, 256)]);
    let last =
        last_in_chain(&bytes, start_sector(&bytes, "A"), minifat_offset);
    // "A" has mini sectors 0 to 3; a new stream gets 4 and 5.
    assert_eq!(last, 3);
    let offset = minifat_offset(&bytes, last);
    write_u32(&mut bytes, offset, 5);
    assert_strict_fails(&bytes, "points to");

    let bytes = change(bytes, |comp| {
        assert_eq!(read(comp, "A"), vec![0xaa; 256]);
        comp.create_stream("C").unwrap().write_all(&[0xcc; 128]).unwrap();
    });

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 256]);
    assert_eq!(read(&mut comp, "C"), vec![0xcc; 128]);
}

/// Two chains run into the same sector; the one that gets there second is
/// cut. Once the first stream is removed and its sectors reused, the
/// pointer left in the file would join the cut stream to the new one.
#[test]
fn fat_sector_pointed_to_twice() {
    let mut bytes = create(&[("A", 0xaa, 4096), ("B", 0xbb, 4096)]);
    let a_last = last_in_chain(&bytes, start_sector(&bytes, "A"), fat_offset);
    let b_last = last_in_chain(&bytes, start_sector(&bytes, "B"), fat_offset);
    assert!(a_last < b_last, "B's pointer is the one cut");
    let offset = fat_offset(&bytes, b_last);
    write_u32(&mut bytes, offset, a_last);
    assert_strict_fails(&bytes, "pointed to twice");

    let bytes = change(bytes, |comp| {
        assert_eq!(read(comp, "B"), vec![0xbb; 4096]);
        comp.remove_stream("A").unwrap();
        comp.create_stream("C").unwrap().write_all(&[0xcc; 4096]).unwrap();
    });

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "B"), vec![0xbb; 4096]);
    assert_eq!(read(&mut comp, "C"), vec![0xcc; 4096]);
}

/// A FAT sector that the FAT marks as free is marked as a FAT sector again
/// in the file once the FAT changes.
#[test]
fn fat_sector_not_marked_in_the_fat() {
    let mut bytes = create(&[("A", 0xaa, 4096)]);
    let fat_sector = read_u32(&bytes, 76);
    let offset = fat_offset(&bytes, fat_sector);
    write_u32(&mut bytes, offset, FREE_SECTOR);
    assert_strict_fails(&bytes, "is not marked as such");

    let bytes = change(bytes, |comp| {
        comp.create_stream("C").unwrap().write_all(&[0xcc; 4096]).unwrap();
    });

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 4096]);
    assert_eq!(read(&mut comp, "C"), vec![0xcc; 4096]);
}

/// Writing within a stream's current length doesn't change the FAT, and
/// leaves the repairs unwritten.
#[test]
fn writing_without_changing_the_fat_leaves_it() {
    let mut bytes = create(&[("A", 0xaa, 4096)]);
    let last = last_in_chain(&bytes, start_sector(&bytes, "A"), fat_offset);
    let offset = fat_offset(&bytes, last);
    write_u32(&mut bytes, offset, 1000);

    let bytes = change(bytes, |comp| {
        comp.open_stream("A").unwrap().write_all(&[0x11; 512]).unwrap();
    });

    assert_strict_fails(&bytes, "points to");
    assert_eq!(read_u32(&bytes, offset), 1000);
}

/// Reads stream `name`, returning the bytes read before any error and
/// whether there was one.
fn read_lossy(
    comp: &mut CompoundFile<Cursor<Vec<u8>>>,
    name: &str,
) -> (Vec<u8>, bool) {
    let mut data = Vec::new();
    let failed =
        comp.open_stream(name).unwrap().read_to_end(&mut data).is_err();
    (data, failed)
}

/// A stream whose chain is cut by a pointer past the end of the file is
/// shorter than its length, and reading it fails. Without the repair
/// written, a new stream given that sector would complete the old chain:
/// reading the old stream would then succeed, with the new stream's bytes
/// as its end.
#[test]
fn a_cut_stream_does_not_read_another_streams_data() {
    let mut bytes = create(&[("A", 0xaa, 4096)]);
    let num_sectors = num_sectors(&bytes);
    let start = start_sector(&bytes, "A");
    // Cut "A" after 7 of its 8 sectors, at a pointer to the first sector
    // a new stream will get.
    let seventh = (0..6)
        .fold(start, |sector, _| read_u32(&bytes, fat_offset(&bytes, sector)));
    let offset = fat_offset(&bytes, seventh);
    write_u32(&mut bytes, offset, num_sectors);

    let mut comp = CompoundFile::open(Cursor::new(bytes.clone())).unwrap();
    let (before, failed) = read_lossy(&mut comp, "A");
    assert!(failed, "reading a cut stream fails");
    assert!(before.iter().all(|&byte| byte == 0xaa));

    let bytes = change(bytes, |comp| {
        comp.create_stream("C").unwrap().write_all(&[0xcc; 4096]).unwrap();
    });

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    let (after, failed) = read_lossy(&mut comp, "A");
    let foreign = after.iter().filter(|&&byte| byte != 0xaa).count();
    assert_eq!(foreign, 0, "{} bytes of \"A\" came from \"C\"", foreign);
    assert!(failed, "reading \"A\" still fails");
    assert_eq!(after, before);
    assert_eq!(read(&mut comp, "C"), vec![0xcc; 4096]);
}

/// Two chains in the MiniFAT run into the same mini sector; as in the FAT,
/// the pointer cut must not join the cut stream to a new one.
#[test]
fn minifat_sector_pointed_to_twice() {
    let mut bytes = create(&[("A", 0xaa, 256), ("B", 0xbb, 256)]);
    let a_last =
        last_in_chain(&bytes, start_sector(&bytes, "A"), minifat_offset);
    let b_last =
        last_in_chain(&bytes, start_sector(&bytes, "B"), minifat_offset);
    assert!(a_last < b_last, "B's pointer is the one cut");
    let offset = minifat_offset(&bytes, b_last);
    write_u32(&mut bytes, offset, a_last);
    assert_strict_fails(&bytes, "pointed to twice");

    let bytes = change(bytes, |comp| {
        assert_eq!(read(comp, "B"), vec![0xbb; 256]);
        comp.remove_stream("A").unwrap();
        comp.create_stream("C").unwrap().write_all(&[0xcc; 256]).unwrap();
    });

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "B"), vec![0xbb; 256]);
    assert_eq!(read(&mut comp, "C"), vec![0xcc; 256]);
}

/// Shrinking a stream frees sectors: that is a FAT change too.
#[test]
fn shrinking_a_stream_is_a_first_change() {
    let mut bytes = create(&[("A", 0xaa, 4096), ("B", 0xbb, 8192)]);
    let last = last_in_chain(&bytes, start_sector(&bytes, "A"), fat_offset);
    let offset = fat_offset(&bytes, last);
    let target = num_sectors(&bytes) + 1;
    write_u32(&mut bytes, offset, target);

    let bytes = change(bytes, |comp| {
        comp.open_stream("B").unwrap().set_len(4096).unwrap();
    });

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 4096]);
    assert_eq!(read(&mut comp, "B"), vec![0xbb; 4096]);
}

/// Removing a small stream frees mini sectors: that is a MiniFAT change.
#[test]
fn removing_a_small_stream_is_a_first_change() {
    let mut bytes = create(&[("A", 0xaa, 256), ("B", 0xbb, 256)]);
    let last =
        last_in_chain(&bytes, start_sector(&bytes, "A"), minifat_offset);
    let offset = minifat_offset(&bytes, last);
    write_u32(&mut bytes, offset, 20);

    let bytes = change(bytes, |comp| comp.remove_stream("B").unwrap());

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 256]);
    assert!(!comp.exists("B"));
}

/// FAT entries past the end of the file that are not free, either ones
/// Permissive strips (zero) or ones it cuts off (a chain end), are freed
/// once the FAT changes.
#[test]
fn fat_entries_past_the_end_of_the_file() {
    for stale in [0, END_OF_CHAIN] {
        let mut bytes = create(&[("A", 0xaa, 4096), ("B", 0xbb, 4096)]);
        let end = num_sectors(&bytes);
        for index in [end, end + 3] {
            let offset = fat_offset(&bytes, index);
            write_u32(&mut bytes, offset, stale);
        }
        // Zeros are the known wrong padding of issue #8; other values claim
        // sectors the file does not have.
        let message = if stale == 0 {
            "FAT has"
        } else {
            "file is shorter than its FAT"
        };
        assert_strict_fails(&bytes, message);

        let bytes = change(bytes, |comp| comp.remove_stream("B").unwrap());

        let mut comp = CompoundFile::open_strict(Cursor::new(bytes.clone()))
            .unwrap_or_else(|error| panic!("{:#x}: {}", stale, error));
        assert_eq!(read(&mut comp, "A"), vec![0xaa; 4096]);
        for index in [end, end + 3] {
            assert_eq!(
                read_u32(&bytes, fat_offset(&bytes, index)),
                FREE_SECTOR
            );
        }
    }
}

/// MiniFAT entries past the end of the mini stream that are not free are
/// freed once the MiniFAT changes.
#[test]
fn minifat_entries_past_the_end_of_the_mini_stream() {
    let mut bytes = create(&[("A", 0xaa, 256), ("B", 0xbb, 256)]);
    // "A" and "B" use mini sectors 0 to 7.
    let offset = minifat_offset(&bytes, 12);
    write_u32(&mut bytes, offset, END_OF_CHAIN);
    assert_strict_fails(&bytes, "MiniFAT has");

    let bytes = change(bytes, |comp| comp.remove_stream("B").unwrap());

    let mut comp =
        CompoundFile::open_strict(Cursor::new(bytes.clone())).unwrap();
    assert_eq!(read(&mut comp, "A"), vec![0xaa; 256]);
    assert_eq!(read_u32(&bytes, minifat_offset(&bytes, 12)), FREE_SECTOR);
}

/// A small stream reads in full if its chain is only damaged past the mini
/// sectors that hold its data; changing the stream is refused.
#[test]
fn minifat_chain_damaged_past_the_stream() {
    const DIFAT_SECTOR: u32 = 0xffff_fffc;
    let intact = create(&[("A", 0xaa, 384)]);
    let start = start_sector(&intact, "A");
    let dir = sector_offset(&intact, read_u32(&intact, 48));
    // The fourth of the 6 mini sectors breaks the chain, or loops back.
    for (next, read_error, change_error) in [
        (DIFAT_SECTOR, "is invalid", "is invalid"),
        (start, "duplicate sector id", "also in use elsewhere"),
    ] {
        let mut bytes = intact.clone();
        let offset = minifat_offset(&bytes, start + 3);
        write_u32(&mut bytes, offset, next);

        let open = |len: u32| {
            let mut bytes = bytes.clone();
            write_u32(&mut bytes, dir + 128 + 120, len);
            CompoundFile::open(Cursor::new(bytes)).unwrap()
        };
        assert_eq!(read(&mut open(100), "A"), vec![0xaa; 100]);

        let mut comp = open(100);
        let mut stream = comp.open_stream("A").unwrap();
        let error = stream.set_len(50).unwrap_err().to_string();
        assert!(error.contains(change_error), "{}", error);

        // The fourth mini sector holds part of a 250 byte stream.
        let mut comp = open(250);
        let mut stream = comp.open_stream("A").unwrap();
        let error = stream.read_to_end(&mut Vec::new()).unwrap_err();
        assert!(error.to_string().contains(read_error), "{}", error);
    }
}

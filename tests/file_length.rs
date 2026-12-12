use cfb::{CompoundFile, Version};
use std::io::{Cursor, Read, Write};

/// A file whose last sector holds the end of stream "A" (8000 bytes); "S"
/// (100 bytes) is in the mini stream, before it.
fn a_last(version: Version) -> Vec<u8> {
    let mut comp =
        CompoundFile::create_with_version(version, Cursor::new(Vec::new()))
            .unwrap();
    for (name, byte, len) in [("S", 0x33, 100), ("A", 0x11, 8000)] {
        let mut stream = comp.create_stream(name).unwrap();
        stream.write_all(&vec![byte; len]).unwrap();
        stream.flush().unwrap();
    }
    comp.flush().unwrap();
    comp.into_inner().into_inner()
}

/// A version 3 file whose last sector is its second directory sector.
fn directory_last() -> Vec<u8> {
    let mut comp = CompoundFile::create_with_version(
        Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    // The root and four streams need a second 512-byte directory sector.
    for name in ["a", "b", "c", "d"] {
        comp.create_stream(name).unwrap();
    }
    comp.flush().unwrap();
    comp.into_inner().into_inner()
}

fn sector_len(version: Version) -> usize {
    match version {
        Version::V3 => 512,
        Version::V4 => 4096,
    }
}

fn strict_error(bytes: &[u8]) -> String {
    match CompoundFile::open_strict(Cursor::new(bytes.to_vec())) {
        Ok(_) => panic!("Strict accepted the file"),
        Err(error) => error.to_string(),
    }
}

fn read(bytes: &[u8], name: &str) -> Result<Vec<u8>, String> {
    let mut comp = CompoundFile::open(Cursor::new(bytes.to_vec()))
        .map_err(|error| error.to_string())?;
    let mut data = Vec::new();
    comp.open_stream(name)
        .and_then(|mut stream| stream.read_to_end(&mut data))
        .map_err(|error| error.to_string())?;
    Ok(data)
}

/// Bytes `junk` appended after the file.
fn with_junk(mut bytes: Vec<u8>, junk: usize) -> Vec<u8> {
    bytes.extend(std::iter::repeat_n(0xab, junk));
    bytes
}

#[test]
fn a_file_cut_inside_a_sector() {
    for version in [Version::V3, Version::V4] {
        let bytes = a_last(version);
        let len = bytes.len();
        let sector_len = sector_len(version);
        let last_sector = len / sector_len - 2;
        // Keep half of the bytes of "A" in its last sector.
        let kept = len - sector_len + (8000 % sector_len) / 2;
        let cut = &bytes[..kept];
        assert_eq!(
            strict_error(cut),
            format!(
                "file is shorter than its FAT: sector {} is in use and ends \
                 at byte {}, but the file is only {} bytes long",
                last_sector, len, kept
            )
        );
        assert_eq!(read(cut, "S"), Ok(vec![0x33; 100]));
        assert_eq!(
            read(cut, "A"),
            Err(format!(
                "file is truncated: sector {} ends at byte {}, but the file \
                 is only {} bytes long",
                last_sector, len, kept
            ))
        );
    }
}

#[test]
fn a_file_cut_before_its_last_sectors() {
    let bytes = a_last(Version::V3);
    let len = bytes.len();
    let cut = &bytes[..len - 1024];
    assert_eq!(
        strict_error(cut),
        format!(
            "file is shorter than its FAT: sector {} is in use and ends at \
             byte {}, but the file is only {} bytes long",
            len / 512 - 2,
            len,
            len - 1024
        )
    );
    // Permissive cuts the chain of "A" at the end of the file.
    assert_eq!(
        read(cut, "A"),
        Err("stream is 8000 bytes long, but its sector chain holds only \
             7168 bytes"
            .to_string())
    );
}

#[test]
fn a_file_cut_inside_a_directory_sector() {
    let bytes = directory_last();
    let len = bytes.len();
    let last_sector = len / 512 - 2;
    let cut = &bytes[..len - 100];
    assert_eq!(
        strict_error(cut),
        format!(
            "file is shorter than its FAT: sector {} is in use and ends at \
             byte {}, but the file is only {} bytes long",
            last_sector,
            len,
            len - 100
        )
    );
    match CompoundFile::open(Cursor::new(cut.to_vec())) {
        Ok(_) => panic!("Permissive opened a file with a cut directory"),
        Err(error) => assert_eq!(
            error.to_string(),
            format!(
                "file is truncated: sector {} ends at byte {}, but the file \
                 is only {} bytes long",
                last_sector,
                len,
                len - 100
            )
        ),
    }
}

#[test]
fn sectors_the_fat_does_not_cover() {
    let bytes = a_last(Version::V3);
    let sectors = bytes.len() / 512 - 1;
    // One FAT sector holds 128 entries.
    let bytes = with_junk(bytes, (130 - sectors) * 512);
    assert_eq!(
        strict_error(&bytes),
        "file has 130 sectors, but its FAT sectors hold only 128 entries"
    );
    assert_eq!(read(&bytes, "A"), Ok(vec![0x11; 8000]));
}

#[test]
fn bytes_after_the_last_whole_sector() {
    for version in [Version::V3, Version::V4] {
        let bytes = with_junk(a_last(version), 3);
        assert_eq!(
            strict_error(&bytes),
            "file ends with 3 bytes after its last whole sector"
        );
        assert_eq!(read(&bytes, "A"), Ok(vec![0x11; 8000]));
    }
}

#[test]
fn free_sectors_at_the_end_are_valid() {
    for version in [Version::V3, Version::V4] {
        let bytes = with_junk(a_last(version), 2 * sector_len(version));
        let mut comp =
            CompoundFile::open_strict(Cursor::new(bytes.clone())).unwrap();
        let mut data = Vec::new();
        comp.open_stream("A").unwrap().read_to_end(&mut data).unwrap();
        assert_eq!(data, vec![0x11; 8000]);
    }
}

use cfb::CompoundFile;
use std::{
    fs::read_dir,
    io::{Cursor, Read, Seek, SeekFrom, Write},
    path::Path,
    sync::mpsc,
    thread,
    time::Duration,
};

// Run function on another thread, panic if it takes too long
fn panic_after<T, F>(d: Duration, f: F) -> T
where
    T: Send + 'static,
    F: FnOnce() -> T,
    F: Send + 'static,
{
    let (done_tx, done_rx) = mpsc::channel();
    let handle = thread::spawn(move || {
        let val = f();
        done_tx.send(()).expect("Unable to send completion signal");
        val
    });

    match done_rx.recv_timeout(d) {
        Ok(_) => handle.join().expect("Thread panicked"),
        Err(_) => panic!("Thread took too long"),
    }
}

// Checks to see if a file can be walked over and read properly, or fail if it can not be read
fn can_read(path: &Path) {
    let data = std::fs::read(path).unwrap();

    let cursor = Cursor::new(data);
    let mut cfb = match CompoundFile::open(cursor) {
        Ok(cfb) => cfb,
        Err(_) => return,
    };

    #[allow(clippy::needless_collect)]
    let stream_paths = cfb
        .walk()
        .filter(|e| e.is_stream())
        .map(|e| e.path().to_path_buf())
        .collect::<Vec<_>>();

    let _unused = stream_paths
        .into_iter()
        .map(|s| -> Result<Vec<u8>, std::io::Error> {
            let mut data = Vec::new();
            cfb.open_stream(&s)?.read_to_end(&mut data)?;
            Ok(data)
        })
        .collect::<Vec<_>>();
}

/// Regression test for https://github.com/mdsteele/rust-cfb/issues/16.
#[test]
#[should_panic(
    expected = "Found reference to mini sector 123456789, but MiniFAT has \
                only 2 entries"
)]
fn invalid_mini_sector_issue_16() {
    // Create a CFB file with a mini stream.
    let cursor = Cursor::new(Vec::new());
    let mut comp = CompoundFile::create(cursor).unwrap();
    let version = comp.version();
    comp.create_stream("foo").unwrap().write_all(&[0u8; 80]).unwrap();
    let mut cursor = comp.into_inner();

    // Corrupt the starting mini sector ID of the stream.  Due to how we
    // constructed the CFB file, this will be at byte 116 of the second
    // 128-byte directory entry in the third sector of the CFB file.
    let offset = 116 + 128 + (version.sector_len() as u64) * 2;
    cursor.seek(SeekFrom::Start(offset)).unwrap();
    cursor.write_all(&123456789u32.to_le_bytes()).unwrap();

    // Re-open the CFB file and try to read the mini stream.
    let mut comp = CompoundFile::open(cursor).unwrap();
    let mut data = Vec::new();
    comp.open_stream("foo").unwrap().read_to_end(&mut data).unwrap();
}

/// Regression test for https://github.com/mdsteele/rust-cfb/issues/17.
#[test]
#[should_panic(expected = "DIFAT chain includes duplicate sector index 0")]
fn infinite_loop_difat_issue_17() {
    let data = vec![
        208, 207, 17, 224, 161, 177, 26, 225, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
        128, 0, 0, 0, 0, 62, 0, 3, 0, 254, 255, 9, 0, 6, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 255,
        255, 255, 255, 255, 255, 255, 27, 80, 255, 255, 253, 0, 0, 0, 254,
        255, 255, 255, 28, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0, 8, 0,
        0, 0, 9, 0, 0, 0, 10, 0, 0, 0, 11, 0, 0, 0, 12, 0, 0, 0, 13, 0, 0, 0,
        14, 0, 0, 0, 15, 208, 207, 17, 224, 161, 177, 26, 225, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 3, 0, 254, 255, 9, 0, 6, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 16,
        0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 254, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0,
        0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 0, 0, 0, 16, 0, 0, 0, 17, 0, 0, 0, 18, 0, 0,
        0, 19, 0, 0, 0, 20, 0, 1, 0, 0, 0, 0, 0, 9, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 252, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 253, 255, 255, 255, 27, 0, 0, 0, 254, 255, 255, 255,
        28, 0, 0, 0, 5, 0, 0, 0, 0, 255, 27, 0, 0, 0, 254, 255, 255, 255, 28,
        0, 0, 0, 5, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 62, 0, 3, 0, 254, 255, 9,
        0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0,
        0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 254, 255,
        255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 253, 255, 255, 255, 27, 0, 0, 0,
        254, 255, 255, 255, 28, 0, 0, 0, 5, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 253, 255, 255, 255, 27, 0, 0, 0, 254, 255, 255, 255, 28, 0, 0, 0,
        5, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255,
    ];
    CompoundFile::open(Cursor::new(data)).unwrap();
}

#[test]
#[should_panic(
    expected = "Invalid CFB file (length of 512 < sector length of 4096)"
)]
fn sector_panic_pr_24() {
    let data = vec![
        208, 207, 17, 224, 161, 177, 26, 225, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 254, 255, 12, 0, 6, 0, 0, 0, 0, 0, 255,
        255, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 16, 0, 0, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 59, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 176, 5, 5, 5,
        5, 5, 5, 208, 207, 17, 224, 255, 177, 26, 225, 0, 0, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 176, 5, 5, 5, 5, 5, 5,
        208, 207, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        229, 229, 229, 229, 229, 229, 231, 229, 229, 229, 229, 229, 229, 229,
        229, 229, 229, 229, 0, 229, 255, 255, 255, 255, 255, 255, 223, 255, 5,
        5, 5, 5, 5, 5, 15, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 176, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 13, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 255, 255,
        255, 255, 255, 17, 224, 255, 255, 255, 255, 255, 255, 255, 255, 177,
        26, 225, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255, 8, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 207, 207,
        207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207,
        207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207,
        207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207,
        207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207,
        207, 207, 55, 50, 49, 51, 86, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        207, 207, 207, 207, 207, 12, 0, 0, 0, 0, 0, 0, 0, 207, 207, 207, 207,
        207, 207, 207, 207, 207, 207, 207, 5, 5, 5, 5, 5, 5, 5, 5, 12, 0, 6,
        0, 0, 0, 0, 0, 255, 255, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 255, 255, 255, 255,
        255, 17, 224, 255, 255, 255, 255, 255, 255, 255, 255, 177, 26, 225, 0,
        0, 255, 255, 255, 255, 255, 255, 255, 255, 8, 0,
    ];
    CompoundFile::open(Cursor::new(data)).unwrap();
}

#[test]
#[should_panic(expected = "next_id (4294967293) is invalid")]
fn alloc_panic_pr_24() {
    let mut cfb = cfb::open("tests/panics_fuzzed/alloc_panic").unwrap();
    cfb.walk()
        .filter(|e| e.is_stream())
        .map(|e| e.path().to_path_buf())
        .collect::<Vec<_>>()
        .into_iter()
        .map(|s| {
            let mut data = Vec::new();
            cfb.open_stream(&s).unwrap().read_to_end(&mut data).unwrap();
            Ok((s, data))
        })
        .collect::<Result<std::collections::HashMap<_, _>, std::io::Error>>()
        .unwrap();
}

#[test]
#[should_panic(expected = "next_id (4294967295) is invalid")]
fn minialloc_panic_pr_24() {
    let mut cfb = cfb::open("tests/panics_fuzzed/minialloc_panic").unwrap();
    cfb.walk()
        .filter(|e| e.is_stream())
        .map(|e| e.path().to_path_buf())
        .collect::<Vec<_>>()
        .into_iter()
        .map(|s| {
            let mut data = Vec::new();
            cfb.open_stream(&s).unwrap().read_to_end(&mut data).unwrap();
            Ok((s, data))
        })
        .collect::<Result<std::collections::HashMap<_, _>, std::io::Error>>()
        .unwrap();
}

#[test]
fn check_for_infinite_loops() {
    // Loop through the provided files
    for entry in read_dir("tests/infinite_loops_fuzzed").unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();

        // Test will panic if it takes more than 1 second to load the file ie. stuck in a loop
        panic_after(Duration::from_secs(1), move || can_read(&path))
    }
}

#[rustfmt::skip]
fn difat_terminate_in_freesect() -> Cursor<Vec<u8>> {
    let mut data = Vec::with_capacity(7_864_832);

    // Header
    // =============================
    data.extend_from_slice(&[
        0xd0, 0xcf, 0x11, 0xe0, 0xa1, 0xb1, 0x1a, 0xe1, // Header signature
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Header CLSID
        0x3e, 0x00, // Minor Version
        0x03, 0x00, // Major Version
        0xfe, 0xff, // Byte Order
        0x09, 0x00, // Sector Shift
        0x06, 0x00, // Mini Sector Shift
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Reserved
        0x00, 0x00, 0x00, 0x00, // Number of Directory Sectors
        0x78, 0x00, 0x00, 0x00, // Number of FAT Sectors - 120
        0x01, 0x00, 0x00, 0x00, // First Directory Sector Location
        0x00, 0x00, 0x00, 0x00, // Transaction Signature Number
        0x00, 0x10, 0x00, 0x00, // Mini Stream Cutoff Size
        0xfe, 0xff, 0xff, 0xff, // First Mini FAT Sector Location - end of chain
        0x00, 0x00, 0x00, 0x00, // Number of Mini FAT Sectors - None
        0x02, 0x00, 0x00, 0x00, // First DIFAT Sector Location
        0x01, 0x00, 0x00, 0x00, // Number of DIFAT Sectors
    ]);
    // First 109 DIFAT Sectors
    data.extend_from_slice(&[0x00, 0x00, 0x00, 0x00]);
    for i in 0..108 {
        data.extend_from_slice(&[i + 3, 0x00, 0x00, 0x00]);
    }

    // First FAT Sector
    // =============================
    data.extend_from_slice(&[
        0xfd, 0xff, 0xff, 0xff, // FAT sector - The current sector
        0xfe, 0xff, 0xff, 0xff, // Directory - End of chain, just the one
        0xfc, 0xff, 0xff, 0xff, // DIFAT #2
    ]);
    // The remaining 119 FAT sectors
    for _ in 0..119 {
        data.extend_from_slice(&[0xfd, 0xff, 0xff, 0xff]);
    }
    // The first 6 sectors for content, make it all one stream
    for i in 0..6 {
        data.extend_from_slice(&[i + 123, 0x00, 0x00, 0x00]);
    }

    // Directory
    // =============================
    // Root entry
    data.extend_from_slice(&[
        b'R', 0x00, b'o', 0x00, b'o', 0x00, b't', 0x00, b' ', 0x00, b'E', 0x00, b'n', 0x00, b't', 0x00,
        b'r', 0x00, b'y', 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Directory Entry Name
        0x16, 0x00, // Directory Entry Name Length
        0x05, // Object Type - Root Storage Object
        0x00, // Color Flag - red
        0xff, 0xff, 0xff, 0xff, // Left Sibling ID - None
        0xff, 0xff, 0xff, 0xff, // Right Sibling ID - None
        0x01, 0x00, 0x00, 0x00, // Child ID - Stream 1
        0x00, 0x67, 0x61, 0x56, 0x54, 0xc1, 0xce, 0x11, 0x85, 0x53, 0x00, 0xaa, 0x00, 0xa1, 0xf9, 0x5b, // CLSID
        0x00, 0x00, 0x00, 0x00, // State Bits
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Creation Time
        0xb0, 0xfd, 0x97, 0x18, 0xab, 0xe9, 0xc4, 0x01, // Modification Time
        0x00, 0x00, 0x00, 0x00, // Starting Sector Location - Mini-stream, None as not using
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Stream Size - Mini-stream, None as not using
    ]);
    // Stream 1
    data.extend_from_slice(&[
        b'S', 0x00, b't', 0x00, b'r', 0x00, b'e', 0x00, b'a', 0x00, b'm', 0x00, b' ', 0x00, b'1', 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Directory Entry Name
        0x12, 0x00, // Directory Entry Name Length
        0x02, // Object Type - Stream Object
        0x01, // Color Flag - black
        0xff, 0xff, 0xff, 0xff, // Left Sibling ID - None
        0xff, 0xff, 0xff, 0xff, // Right Sibling ID - None
        0xff, 0xff, 0xff, 0xff, // Child ID - No stream
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // CLSID
        0x00, 0x00, 0x00, 0x00, // State Bits
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Creation Time
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Modification Time
        0x7c, 0x00, 0x00, 0x00, // Starting Sector Location - 124
        0x00, 0x0c, 0x77, 0x00, 0x00, 0x00, 0x00, 0x00, // Stream Size - 7_801_856 bytes
        // ((119 FAT pages * 128 sectors per page) + 6 sectors from 1st page) * 512 bytes per sector
    ]);
    // Unused
    data.extend_from_slice(&[
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Directory Entry Name
        0x00, 0x00, // Directory Entry Name Length
        0x00, // Object Type
        0x00, // Color Flag
        0xff, 0xff, 0xff, 0xff, // Left Sibling ID - None
        0xff, 0xff, 0xff, 0xff, // Right Sibling ID - None
        0xff, 0xff, 0xff, 0xff, // Child ID - No stream
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // CLSID
        0x00, 0x00, 0x00, 0x00, // State Bits
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Creation Time
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Modification Time
        0x00, 0x00, 0x00, 0x00, // Starting Sector Location
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Stream Size
    ]);
    // Unused
    data.extend_from_slice(&[
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Directory Entry Name
        0x00, 0x00, // Directory Entry Name Length
        0x00, // Object Type
        0x00, // Color Flag
        0xff, 0xff, 0xff, 0xff, // Left Sibling ID - None
        0xff, 0xff, 0xff, 0xff, // Right Sibling ID - None
        0xff, 0xff, 0xff, 0xff, // Child ID - No stream
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // CLSID
        0x00, 0x00, 0x00, 0x00, // State Bits
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Creation Time
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Modification Time
        0x00, 0x00, 0x00, 0x00, // Starting Sector Location
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // Stream Size
    ]);

    // DIFAT #2
    // =============================
    // DIFAT Sectors 110 to 120
    for i in 0..11 {
        data.extend_from_slice(&[i + 111, 0x00, 0x00, 0x00]);
    }
    // Pad out the rest of the sector with free sector markers
    for _ in 0..116 {
        data.extend_from_slice(&[0xff, 0xff, 0xff, 0xff]);
    }
    // Next DIFAT Sector Location
    // NOTE: This is wrong and should be 0xfffffffe
    data.extend_from_slice(&[0xff, 0xff, 0xff, 0xff]);

    // Subsequent FAT Sectors
    // =============================
    let mut lower = 128;
    let mut upper = 0;
    let range = (119 * 128) - 1;
    for _ in 0..range {
        if lower == 0xff {
            lower = 0x00;
            upper += 1;
        } else {
            lower += 1;
        }
        data.extend_from_slice(&[lower, upper, 0x00, 0x00]);
    }
    // End the chain with an end of chain marker
    data.extend_from_slice(&[0xfe, 0xff, 0xff, 0xff]);

    // The stream data
    // =============================
    let sectors = (119 * 128) + 6;
    for _ in 0..sectors {
        data.extend_from_slice(&[
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ]);
    }

    Cursor::new(data)
}

#[test]
fn open_difat_terminate_freesect() {
    CompoundFile::open(difat_terminate_in_freesect()).unwrap();
}

#[test]
#[should_panic(
    expected = "DIFAT chain must terminate with 4294967294, not 4294967295"
)]
fn open_strict_difat_terminate_freesect() {
    CompoundFile::open_strict(difat_terminate_in_freesect()).unwrap();
}

/// Regression test for https://github.com/mdsteele/rust-cfb/issues/52.
#[test]
#[should_panic(
    expected = "Directory chain includes at least 2 sectors which is greater than header num_dir_sectors 1"
)]
fn invalid_num_dir_sectors_issue_52() {
    // Create a CFB file with 2 sectors for the directory.
    let cursor = Cursor::new(Vec::new());
    let mut comp = CompoundFile::create(cursor).unwrap();
    // root + 31 entries in the first sector
    // 1 stream entry in the second sector
    for i in 0..32 {
        let path = format!("stream{i}");
        let path = Path::new(&path);
        comp.create_stream(path).unwrap();
    }
    comp.flush().unwrap();

    // update the header and set num_dir_sectors = 1 instead of 2
    let mut cursor = comp.into_inner();
    cursor.seek(SeekFrom::Start(40)).unwrap();
    cursor.write_all(&1u32.to_le_bytes()).unwrap();
    cursor.flush().unwrap();

    // Read the file back in.
    CompoundFile::open_strict(cursor).unwrap();
}

//===========================================================================//

// Regression tests for https://github.com/mdsteele/rust-cfb/issues/80.

fn le_u16(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]])
}

fn le_u32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([
        bytes[at],
        bytes[at + 1],
        bytes[at + 2],
        bytes[at + 3],
    ])
}

/// Builds a V3 file with two 60000-byte streams, then returns its bytes
/// together with the byte offset of the first FAT sector.
fn file_with_two_streams(remove_scratch: bool) -> (Vec<u8>, usize) {
    let mut buf = Cursor::new(Vec::new());
    {
        let mut comp =
            CompoundFile::create_with_version(cfb::Version::V3, &mut buf)
                .unwrap();
        comp.create_storage("/BodyText").unwrap();
        comp.create_stream("/scratch")
            .unwrap()
            .write_all(&[1u8; 60_000])
            .unwrap();
        comp.create_stream("/BodyText/Section0")
            .unwrap()
            .write_all(&[7u8; 60_000])
            .unwrap();
        if remove_scratch {
            comp.remove_stream("/scratch").unwrap();
        }
        comp.flush().unwrap();
    }
    let bytes = buf.into_inner();
    let sector_size = 1usize << le_u16(&bytes, 30);
    let fat_base = (le_u32(&bytes, 76) as usize + 1) * sector_size;
    (bytes, fat_base)
}

fn read_stream(
    comp: &mut CompoundFile<Cursor<Vec<u8>>>,
    path: &str,
) -> Vec<u8> {
    let mut data = Vec::new();
    comp.open_stream(path).unwrap().read_to_end(&mut data).unwrap();
    data
}

const OUT_OF_RANGE: u32 = 0x1E55_5E69;

/// A free FAT entry that points past the end of the file.  No chain runs
/// through it, so every stream is still fully reachable.
fn free_entry_points_out_of_range() -> Cursor<Vec<u8>> {
    let (mut bytes, fat_base) = file_with_two_streams(true);
    let at = (0..128)
        .map(|i| fat_base + 4 * i)
        .find(|&at| le_u32(&bytes, at) == u32::MAX)
        .expect("no free FAT entry");
    bytes[at..at + 4].copy_from_slice(&OUT_OF_RANGE.to_le_bytes());
    Cursor::new(bytes)
}

#[test]
fn open_free_entry_points_out_of_range_issue_80() {
    let mut comp =
        CompoundFile::open(free_entry_points_out_of_range()).unwrap();
    assert_eq!(read_stream(&mut comp, "/BodyText/Section0"), [7u8; 60_000]);
}

#[test]
#[should_panic(expected = "points to 508911209")]
fn open_strict_free_entry_points_out_of_range_issue_80() {
    CompoundFile::open_strict(free_entry_points_out_of_range()).unwrap();
}

/// A FAT entry inside the first stream's chain points past the end of the
/// file.  Only that stream is affected; the other one still reads in full.
#[test]
fn open_chain_entry_points_out_of_range_issue_80() {
    let (mut bytes, fat_base) = file_with_two_streams(false);
    // The scratch stream was written first, so its chain occupies the
    // sectors right after the FAT and directory sectors.
    let at = fat_base + 4 * 50;
    assert_eq!(le_u32(&bytes, at), 51, "sector 50 should link to 51");
    bytes[at..at + 4].copy_from_slice(&OUT_OF_RANGE.to_le_bytes());
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    assert_eq!(read_stream(&mut comp, "/BodyText/Section0"), [7u8; 60_000]);
    let mut truncated = Vec::new();
    let result =
        comp.open_stream("/scratch").unwrap().read_to_end(&mut truncated);
    assert!(
        result.is_err() || truncated.len() < 60_000,
        "the scratch stream should not read in full"
    );
}

/// Counts the bytes read through it.
struct CountingReader<R> {
    inner: R,
    bytes_read: std::rc::Rc<std::cell::Cell<usize>>,
}

impl<R: Read> Read for CountingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.bytes_read.set(self.bytes_read.get() + n);
        Ok(n)
    }
}

impl<R: Seek> Seek for CountingReader<R> {
    fn seek(&mut self, pos: SeekFrom) -> std::io::Result<u64> {
        self.inner.seek(pos)
    }
}

/// A file whose DIFAT lists one of its FAT sectors (the `which`th entry of
/// the header DIFAT) thousands of times, with the header's FAT sector count
/// set to match.
fn difat_repeats_fat_sector(which: usize) -> Vec<u8> {
    const NUM_DIFAT_SECTORS: u32 = 20;
    let (mut bytes, _) = file_with_two_streams(false);
    let sector_size = 1usize << le_u16(&bytes, 30);
    assert_eq!((bytes.len() - sector_size) % sector_size, 0);
    let first_difat_sector = (bytes.len() / sector_size - 1) as u32;
    let fat_sector = le_u32(&bytes, 76 + 4 * which);
    assert_ne!(fat_sector, u32::MAX, "not enough FAT sectors");
    assert_eq!(fat_sector == 0, which == 0);
    let fat_sector = fat_sector.to_le_bytes();
    for i in 0..109 {
        bytes[76 + 4 * i..80 + 4 * i].copy_from_slice(&fat_sector);
    }
    let entries_per_difat_sector = sector_size / 4 - 1;
    for i in 0..NUM_DIFAT_SECTORS {
        for _ in 0..entries_per_difat_sector {
            bytes.extend_from_slice(&fat_sector);
        }
        let next = if i + 1 == NUM_DIFAT_SECTORS {
            0xFFFF_FFFE
        } else {
            first_difat_sector + i + 1
        };
        bytes.extend_from_slice(&next.to_le_bytes());
    }
    let num_fat_sectors =
        109 + NUM_DIFAT_SECTORS * entries_per_difat_sector as u32;
    bytes[44..48].copy_from_slice(&num_fat_sectors.to_le_bytes());
    bytes[68..72].copy_from_slice(&first_difat_sector.to_le_bytes());
    bytes[72..76].copy_from_slice(&NUM_DIFAT_SECTORS.to_le_bytes());
    bytes
}

type CountedFile = CompoundFile<CountingReader<Cursor<Vec<u8>>>>;

/// Opens the file, also returning how many bytes that read from it.
fn open_counting_reads(
    bytes: Vec<u8>,
    strict: bool,
) -> (std::io::Result<CountedFile>, usize) {
    let bytes_read = std::rc::Rc::new(std::cell::Cell::new(0));
    let reader = CountingReader {
        inner: Cursor::new(bytes),
        bytes_read: bytes_read.clone(),
    };
    let result = if strict {
        CompoundFile::open_strict(reader)
    } else {
        CompoundFile::open(reader)
    };
    (result, bytes_read.get())
}

/// Opens the file, asserting that doing so reads at most twice its length,
/// and returns the error message if opening failed.
fn open_with_bounded_reads(bytes: Vec<u8>, strict: bool) -> Option<String> {
    let file_len = bytes.len();
    let (result, bytes_read) = open_counting_reads(bytes, strict);
    assert!(
        bytes_read <= 2 * file_len,
        "read {} bytes to open a {} byte file",
        bytes_read,
        file_len
    );
    result.err().map(|err| err.to_string())
}

/// Regression test for https://github.com/mdsteele/rust-cfb/issues/98.
#[test]
fn open_difat_repeats_fat_sector_issue_98() {
    for &strict in &[false, true] {
        let err = open_with_bounded_reads(difat_repeats_fat_sector(1), strict)
            .expect("open should fail");
        assert!(err.contains("more than once"), "unexpected error: {}", err);
    }
}

/// Repeats of sector 0 look like invalid zero padding, so Permissive skips
/// them instead of failing, but must not read the sector again each time.
#[test]
fn open_difat_repeats_sector_zero_issue_98() {
    open_with_bounded_reads(difat_repeats_fat_sector(0), false);
    let err = open_with_bounded_reads(difat_repeats_fat_sector(0), true)
        .expect("strict open should fail");
    assert!(err.contains("more than once"), "unexpected error: {}", err);
}

/// A header DIFAT padded with zeros instead of FREE_SECTOR repeats sector 0.
/// Permissive must keep opening such a file, without reading sector 0 again
/// for each padding entry, and Strict must reject it.
#[test]
fn open_zero_padded_header_difat() {
    let (valid, _) = file_with_two_streams(false);
    assert_eq!(le_u32(&valid, 76), 0, "sector 0 should be a FAT sector");
    let first_free = (0..109)
        .find(|&i| le_u32(&valid, 76 + 4 * i) == u32::MAX)
        .expect("no free header DIFAT entry");
    assert!(first_free > 1, "expected more than one FAT sector");
    let mut padded = valid.clone();
    padded[76 + 4 * first_free..76 + 4 * 109].fill(0);

    let (result, valid_bytes_read) = open_counting_reads(valid, false);
    result.unwrap();
    let (result, padded_bytes_read) =
        open_counting_reads(padded.clone(), false);
    let mut comp = result.unwrap();
    // The header is read up to its first FREE_SECTOR entry, which the padded
    // file doesn't have; nothing else may be read an extra time.
    let extra_header_bytes = 4 * (108 - first_free);
    assert_eq!(padded_bytes_read, valid_bytes_read + extra_header_bytes);
    for &name in &["/scratch", "/BodyText/Section0"] {
        let mut data = Vec::new();
        comp.open_stream(name).unwrap().read_to_end(&mut data).unwrap();
        assert_eq!(data.len(), 60_000, "{}", name);
    }

    assert!(CompoundFile::open_strict(Cursor::new(padded)).is_err());
}

/// A file with a stream "big" of `big_len` bytes and ten more streams whose
/// directory entries claim the same chain, starting `skip_sectors` sectors
/// into it.
fn file_with_streams_sharing_a_chain(
    big_len: usize,
    skip_sectors: u32,
) -> Vec<u8> {
    let mut comp = CompoundFile::create(Cursor::new(Vec::new())).unwrap();
    let sector_len = comp.version().sector_len();
    comp.create_stream("big").unwrap().write_all(&vec![7u8; big_len]).unwrap();
    for i in 0..10 {
        comp.create_stream(format!("s{}", i)).unwrap();
    }
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();

    // Directory entries are 128 bytes long and aligned; a stream's entry has
    // object type 2 at offset 66, its start sector at 116 and length at 120.
    let is_stream_named = |bytes: &[u8], at: usize, first: u8, len: u16| {
        bytes[at + 66] == 2
            && bytes[at] == first
            && bytes[at + 1] == 0
            && le_u16(bytes, at + 64) == len
    };
    let entries = (0..bytes.len() / 128).map(|i| i * 128);
    let big = entries
        .clone()
        .find(|&at| is_stream_named(&bytes, at, b'b', 8))
        .expect("no entry for big");
    let start = le_u32(&bytes, big + 116) + skip_sectors;
    let len = (big_len - skip_sectors as usize * sector_len) as u64;
    let others: Vec<usize> =
        entries.filter(|&at| is_stream_named(&bytes, at, b's', 6)).collect();
    assert_eq!(others.len(), 10);
    for at in others {
        bytes[at + 116..at + 120].copy_from_slice(&start.to_le_bytes());
        bytes[at + 120..at + 128].copy_from_slice(&len.to_le_bytes());
    }
    bytes
}

/// Several streams claiming the same sectors would let a small file read
/// back as many times its size.  Strict rejects that.  Permissive reads
/// every stream as the data its chain holds, but refuses to change or
/// remove any of them, as that would corrupt the others.
fn check_streams_sharing_a_chain(big_len: usize, skip_sectors: u32) {
    let bytes = file_with_streams_sharing_a_chain(big_len, skip_sectors);

    let err = CompoundFile::open_strict(Cursor::new(bytes.clone()))
        .expect_err("strict open should fail");
    assert!(
        err.to_string().contains("which is already in use"),
        "unexpected error: {}",
        err
    );

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    let sector_len = comp.version().sector_len();
    let shared_len = big_len - skip_sectors as usize * sector_len;
    assert_eq!(read_stream(&mut comp, "/big"), vec![7u8; big_len]);
    for i in 0..10 {
        let name = format!("/s{}", i);
        assert_eq!(read_stream(&mut comp, &name), vec![7u8; shared_len]);
    }

    let assert_refused = |result: std::io::Result<()>, what: &str| {
        let err = result.expect_err(what);
        assert!(
            err.to_string().contains("also in use elsewhere"),
            "unexpected error for {}: {}",
            what,
            err
        );
    };
    for name in ["/big", "/s0", "/s9"] {
        let mut stream = comp.open_stream(name).unwrap();
        stream.write_all(b"x").unwrap();
        assert_refused(stream.flush(), "write");
        let mut stream = comp.open_stream(name).unwrap();
        assert_refused(stream.set_len(10), "set_len");
        assert_refused(comp.create_stream(name).map(|_| ()), "replace");
        assert_refused(comp.remove_stream(name), "remove");
    }

    // The rest of the file can still be written to.
    comp.create_stream("/new").unwrap().write_all(&[9u8; 5000]).unwrap();
    comp.flush().unwrap();
    let mut comp = CompoundFile::open(comp.into_inner()).unwrap();
    assert_eq!(read_stream(&mut comp, "/new"), vec![9u8; 5000]);
    assert_eq!(read_stream(&mut comp, "/big"), vec![7u8; big_len]);
    assert_eq!(read_stream(&mut comp, "/s5"), vec![7u8; shared_len]);
}

#[test]
fn streams_sharing_a_chain() {
    check_streams_sharing_a_chain(60_000, 0);
}

#[test]
fn streams_sharing_the_end_of_a_chain() {
    check_streams_sharing_a_chain(60_000, 2);
}

#[test]
fn streams_sharing_a_mini_chain() {
    check_streams_sharing_a_chain(1000, 0);
}

/// Creates a V3 file with a stream big enough to need `num_fat_sectors` FAT
/// sectors.
fn file_needing_fat_sectors(num_fat_sectors: usize) -> Vec<u8> {
    let mut cfb = CompoundFile::create_with_version(
        cfb::Version::V3,
        Cursor::new(Vec::new()),
    )
    .unwrap();
    let len = (num_fat_sectors - 1) * 128 * 512;
    cfb.create_stream("/data").unwrap().write_all(&vec![7; len]).unwrap();
    cfb.flush().unwrap();
    let bytes = cfb.into_inner().into_inner();
    assert_eq!(le_u32(&bytes, 44) as usize, num_fat_sectors);
    bytes
}

fn open_error(bytes: &[u8], strict: bool) -> String {
    let cursor = Cursor::new(bytes.to_vec());
    let result = if strict {
        CompoundFile::open_strict(cursor)
    } else {
        CompoundFile::open(cursor)
    };
    match result {
        Ok(_) => panic!("opening the truncated file succeeded"),
        Err(error) => error.to_string(),
    }
}

#[test]
fn truncated_before_a_fat_sector() {
    let mut bytes = file_needing_fat_sectors(2);
    let second_fat_sector = le_u32(&bytes, 80);
    let start = (second_fat_sector as usize + 1) * 512;
    bytes.truncate(start);
    for strict in [false, true] {
        assert_eq!(
            open_error(&bytes, strict),
            format!(
                "File is truncated: FAT sector {} starts at byte {}, but \
                 the file is only {} bytes long",
                second_fat_sector, start, start
            )
        );
    }
}

#[test]
fn truncated_before_a_difat_sector() {
    // The header lists 109 FAT sectors; the 110th needs a DIFAT sector.
    let mut bytes = file_needing_fat_sectors(110);
    let first_difat_sector = le_u32(&bytes, 68);
    let start = (first_difat_sector as usize + 1) * 512;
    bytes.truncate(start);
    for strict in [false, true] {
        assert_eq!(
            open_error(&bytes, strict),
            format!(
                "File is truncated: DIFAT sector {} starts at byte {}, but \
                 the file is only {} bytes long",
                first_difat_sector, start, start
            )
        );
    }
}

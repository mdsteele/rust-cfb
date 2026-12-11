#![no_main]
//! Opens a fuzzed file and copies it with `copy_to`.
//!
//! If every stream in the file reads and no storage holds two entries with
//! the same name, the copy must succeed. A copy must pass Strict validation
//! and hold the same entries, with the same metadata and data. The order
//! `walk` gives can differ, as a malformed file can have a misordered tree.
use cfb::CompoundFile;
use libfuzzer_sys::fuzz_target;
use std::collections::HashSet;
use std::io::{Cursor, ErrorKind, Read};
use std::path::PathBuf;

/// What can be seen of an entry.
#[derive(Debug, PartialEq)]
struct Seen {
    name: String,
    path: PathBuf,
    is_stream: bool,
    state_bits: u32,
    /// The CLSID and timestamps of a storage; streams have none.
    storage_meta:
        Option<(String, std::time::SystemTime, std::time::SystemTime)>,
}

/// Every entry, sorted by path, with a stream's data or why it can't be read.
type Look = Vec<(Seen, Option<Result<Vec<u8>, ErrorKind>>)>;

fn look<F: Read + std::io::Seek>(comp: &mut CompoundFile<F>) -> Look {
    let seen: Vec<Seen> = comp
        .walk()
        .map(|e| Seen {
            name: e.name().to_string(),
            path: e.path().to_path_buf(),
            is_stream: e.is_stream(),
            state_bits: e.state_bits(),
            storage_meta: if e.is_stream() {
                None
            } else {
                Some((e.clsid().to_string(), e.created(), e.modified()))
            },
        })
        .collect();
    let mut look: Look = seen
        .into_iter()
        .map(|s| {
            let data = if s.is_stream {
                let mut data = Vec::new();
                Some(
                    comp.open_stream(&s.path)
                        .and_then(|mut stream| stream.read_to_end(&mut data))
                        .map(|_| data)
                        .map_err(|e| e.kind()),
                )
            } else {
                None
            };
            (s, data)
        })
        .collect();
    look.sort_by(|a, b| a.0.path.cmp(&b.0.path));
    look
}

fuzz_target!(|data: &[u8]| {
    let mut comp = match CompoundFile::open(Cursor::new(data)) {
        Ok(comp) => comp,
        Err(_) => return,
    };
    let source = look(&mut comp);
    let all_readable =
        source.iter().all(|(_, data)| !matches!(data, Some(Err(_))));
    let mut paths = HashSet::new();
    let unique_names =
        source.iter().all(|(s, _)| paths.insert(s.path.clone()));

    let copy = match comp.copy_to(Cursor::new(Vec::new())) {
        Ok(copy) => copy,
        Err(error) => {
            assert!(
                !all_readable
                    || (!unique_names
                        && error.kind() == ErrorKind::AlreadyExists),
                "copy_to failed on a file whose streams all read: {}",
                error
            );
            return;
        }
    };

    let bytes = copy.into_inner().into_inner();
    let mut copy = CompoundFile::open_strict(Cursor::new(bytes))
        .unwrap_or_else(|e| panic!("The copy fails Strict: {}", e));
    let copied = look(&mut copy);
    assert_eq!(
        source.iter().map(|(s, _)| s).collect::<Vec<_>>(),
        copied.iter().map(|(s, _)| s).collect::<Vec<_>>(),
        "The copy's entries differ"
    );
    for ((entry, source), (_, copied)) in source.iter().zip(copied.iter()) {
        if let (Some(Ok(source)), Some(copied)) = (source, copied) {
            match copied {
                Ok(copied) => assert!(
                    source == copied,
                    "{:?} reads back {} bytes from the copy, differing from \
                     the {} bytes in the source",
                    entry.path,
                    copied.len(),
                    source.len()
                ),
                Err(kind) => panic!(
                    "{:?} reads from the source but not the copy: {:?}",
                    entry.path, kind
                ),
            }
        }
    }
});

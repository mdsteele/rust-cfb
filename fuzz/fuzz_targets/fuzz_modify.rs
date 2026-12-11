#![no_main]
//! Opens a fuzzed file and changes it.
//!
//! The input is a count of changes, the changes (four bytes each), and the
//! file.  A file Strict validation accepts must take every change, come out
//! still passing Strict, read back what was written, keep every stream it
//! didn't touch, and grow by only about what was written.  Files Strict
//! rejects are skipped.
//!
//! Seed the corpus with valid files first, as random bytes rarely parse:
//!
//!   cargo run --manifest-path fuzz/Cargo.toml --bin make_modify_seeds -- fuzz/corpus/fuzz_modify
//!   cargo fuzz run fuzz_modify
use cfb::CompoundFile;
use libfuzzer_sys::fuzz_target;
use std::collections::BTreeMap;
use std::io::{Cursor, Read, Seek, SeekFrom, Write};

/// Stream lengths around the mini stream cutoff (4096) and sector sizes.
const LENS: [usize; 8] = [0, 1, 63, 100, 4095, 4096, 5000, 70000];

fuzz_target!(|data: &[u8]| {
    let Some((&count, rest)) = data.split_first() else { return };
    let count = (count % 8) as usize;
    if rest.len() < count * 4 {
        return;
    }
    let (ops, file) = rest.split_at(count * 4);

    let mut comp = match CompoundFile::open_strict(Cursor::new(file.to_vec()))
    {
        Ok(comp) => comp,
        Err(_) => return,
    };
    let mut model: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for entry in comp.walk().filter(|e| e.is_stream()).collect::<Vec<_>>() {
        let path = entry.path().to_str().unwrap().to_string();
        let mut content = Vec::new();
        comp.open_stream(&path)
            .and_then(|mut s| s.read_to_end(&mut content))
            .unwrap_or_else(|e| {
                panic!("{} unreadable in a file Strict accepted: {}", path, e)
            });
        model.insert(path, content);
    }
    let paths: Vec<String> = model.keys().cloned().collect();

    let mut written = 0usize;
    for op in ops.chunks(4) {
        let (kind, which, len, fill) =
            (op[0], op[1] as usize, LENS[(op[2] % 8) as usize], op[3]);
        // An existing stream, or a new one.
        let path = if paths.is_empty() || which % 3 == 0 {
            format!("/new{}", which % 4)
        } else {
            paths[which % paths.len()].clone()
        };
        let result = match kind % 4 {
            0 | 1 => {
                // Write `len` bytes at the start (0) or the end (1).
                let content = vec![fill; len];
                let result = (|| {
                    let mut stream = if model.contains_key(&path) {
                        comp.open_stream(&path)?
                    } else {
                        comp.create_stream(&path)?
                    };
                    if kind % 4 == 1 {
                        stream.seek(SeekFrom::End(0))?;
                    }
                    stream.write_all(&content)?;
                    stream.flush()
                })();
                if result.is_ok() {
                    let entry = model.entry(path.clone()).or_default();
                    let at = if kind % 4 == 1 { entry.len() } else { 0 };
                    if entry.len() < at + len {
                        entry.resize(at + len, 0);
                    }
                    entry[at..at + len].copy_from_slice(&content);
                    written += len;
                }
                result
            }
            2 => {
                let result = if model.contains_key(&path) {
                    comp.open_stream(&path)
                        .and_then(|mut s| s.set_len(len as u64))
                } else {
                    comp.create_stream(&path)
                        .and_then(|mut s| s.set_len(len as u64))
                };
                if result.is_ok() {
                    model.entry(path.clone()).or_default().resize(len, 0);
                    written += len;
                }
                result
            }
            _ => {
                if !model.contains_key(&path) {
                    continue;
                }
                let result = comp.remove_stream(&path);
                if result.is_ok() {
                    model.remove(&path);
                }
                result
            }
        };
        if let Err(error) = result {
            panic!(
                "a change to {} failed on a file Strict accepted: {}",
                path, error
            );
        }
    }
    if let Err(error) = comp.flush() {
        panic!("flush failed on a file Strict accepted: {}", error);
    }
    let out = comp.into_inner().into_inner();
    let allowed = file.len() + 2 * written + 64 * 1024;
    assert!(
        out.len() <= allowed,
        "grew from {} to {} bytes, writing {}",
        file.len(),
        out.len(),
        written
    );

    let mut comp =
        CompoundFile::open_strict(Cursor::new(out)).unwrap_or_else(|e| {
            panic!("the changed file no longer passes Strict: {}", e)
        });
    for (path, content) in &model {
        let mut back = Vec::new();
        comp.open_stream(path)
            .and_then(|mut s| s.read_to_end(&mut back))
            .unwrap_or_else(|e| panic!("{}: {}", path, e));
        assert!(
            back == *content,
            "{} reads back {} bytes, differing from what was written",
            path,
            back.len()
        );
    }
});

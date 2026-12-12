#![no_main]
//! Opens a fuzzed file and changes it: the write side on malformed input.
//!
//! The input is a count of changes, the changes (four bytes each), and the
//! file.  A file Strict validation accepts must take every change, come out
//! still passing Strict, read back what was written, and keep every stream
//! it didn't touch.  A file only Permissive validation opens may refuse a
//! change, but must not panic, and streams written to must read back what
//! was written.  Either way the file may only grow by about what was
//! written.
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

    let (mut comp, strict) =
        match CompoundFile::open_strict(Cursor::new(file.to_vec())) {
            Ok(comp) => (comp, true),
            Err(_) => match CompoundFile::open(Cursor::new(file.to_vec())) {
                Ok(comp) => (comp, false),
                Err(_) => return,
            },
        };
    let mut model: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for entry in comp.walk().filter(|e| e.is_stream()).collect::<Vec<_>>() {
        let path = entry.path().to_str().unwrap().to_string();
        let mut content = Vec::new();
        let read = comp
            .open_stream(&path)
            .and_then(|mut s| s.read_to_end(&mut content));
        if read.is_ok() {
            model.insert(path, content);
        } else {
            assert!(!strict, "{} unreadable in a file Strict accepted", path);
        }
    }
    let paths: Vec<String> = model.keys().cloned().collect();

    let mut written = 0usize;
    let mut touched: Vec<String> = Vec::new();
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
            assert!(
                !strict,
                "a change to {} failed on a file Strict accepted: {}",
                path, error
            );
            // The change may have been partly made; stop checking it.
            model.remove(&path);
            touched.retain(|t| t != &path);
            continue;
        }
        touched.push(path);
    }
    if comp.flush().is_err() {
        assert!(!strict, "flush failed on a file Strict accepted");
        return;
    }
    let out = comp.into_inner().into_inner();
    let allowed = file.len() + 2 * written + 64 * 1024;
    assert!(
        out.len() <= allowed,
        "{}: grew from {} to {} bytes, writing {}",
        if strict { "Strict" } else { "Permissive" },
        file.len(),
        out.len(),
        written
    );

    let reopened = if strict {
        CompoundFile::open_strict(Cursor::new(out))
            .expect("a changed file Strict accepted no longer passes Strict")
    } else {
        match CompoundFile::open(Cursor::new(out)) {
            Ok(comp) => comp,
            Err(_) => return,
        }
    };
    let mut comp = reopened;
    for (path, content) in &model {
        // Under Permissive, untouched streams may read differently (they
        // may share sectors with what changed); written ones may not.
        if !strict && !touched.contains(path) {
            continue;
        }
        let mut back = Vec::new();
        let mode = if strict { "Strict" } else { "Permissive" };
        comp.open_stream(path)
            .and_then(|mut s| s.read_to_end(&mut back))
            .unwrap_or_else(|e| panic!("{}: {}: {}", mode, path, e));
        assert!(
            back == *content,
            "{}: {} reads back {} bytes, differing from what was written",
            mode,
            path,
            back.len()
        );
    }
});

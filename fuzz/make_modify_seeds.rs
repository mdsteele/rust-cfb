//! Writes seed inputs for the `fuzz_modify` target into the directory
//! given: valid files of both versions with small and large streams, each
//! prefixed with no changes, so that the fuzzer starts from files that
//! parse.
use cfb::{CompoundFile, Version};
use std::io::{Cursor, Write};
use std::path::PathBuf;

fn main() {
    let dir =
        PathBuf::from(std::env::args().nth(1).expect("output directory"));
    std::fs::create_dir_all(&dir).unwrap();
    let layouts: [&[(&str, usize)]; 5] = [
        &[("/a", 10)],
        &[("/a", 8192)],
        &[("/Large", 4608), ("/Small", 200)],
        &[("/a", 100), ("/b", 3000), ("/c", 5000), ("/d", 0)],
        &[("/s", 64), ("/st/inner", 700), ("/st/big", 9000)],
    ];
    let mut count = 0;
    for version in [Version::V3, Version::V4] {
        for (index, layout) in layouts.iter().enumerate() {
            let mut comp = CompoundFile::create_with_version(
                version,
                Cursor::new(Vec::new()),
            )
            .unwrap();
            for &(path, len) in layout.iter() {
                if let Some(parent) = path
                    .rsplit_once('/')
                    .map(|(p, _)| p)
                    .filter(|p| !p.is_empty())
                {
                    if !comp.exists(parent) {
                        comp.create_storage(parent).unwrap();
                    }
                }
                let mut stream = comp.create_stream(path).unwrap();
                stream.write_all(&vec![(len % 251) as u8; len]).unwrap();
                stream.flush().unwrap();
            }
            comp.flush().unwrap();
            let file = comp.into_inner().into_inner();
            let mut seed = vec![0u8];
            seed.extend_from_slice(&file);
            std::fs::write(
                dir.join(format!("seed-{:?}-{}", version, index)),
                seed,
            )
            .unwrap();
            count += 1;
        }
    }
    println!("wrote {} seeds to {}", count, dir.display());
}

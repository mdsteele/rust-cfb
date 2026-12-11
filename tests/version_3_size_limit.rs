//! Version 3 files stop growing at 0x7FFF0200 bytes, as on Windows: a change
//! that would pass it fails as a whole and leaves the file as it was.

use cfb::{CompoundFile, Version};
use std::cell::Cell;
use std::collections::HashMap;
use std::fmt;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::rc::Rc;

const LIMIT: u64 = 0x7fff_0200;

/// A file held in memory that stores only the 512-byte blocks that aren't
/// all zeros, so a file of 2 GB of mostly zeros fits.  Its length is shared,
/// so a test can watch it while a `CompoundFile` owns the file.
#[derive(Default)]
struct SparseFile {
    len: Rc<Cell<u64>>,
    pos: u64,
    blocks: HashMap<u64, Vec<u8>>,
}

impl fmt::Debug for SparseFile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SparseFile of {} bytes", self.len.get())
    }
}

impl Read for SparseFile {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let end = self.len.get().min(self.pos + buf.len() as u64);
        let mut done = 0;
        while self.pos < end {
            let (block, offset) = (self.pos / 512, (self.pos % 512) as usize);
            let n = (512 - offset).min((end - self.pos) as usize);
            match self.blocks.get(&block) {
                Some(data) => buf[done..done + n]
                    .copy_from_slice(&data[offset..offset + n]),
                None => buf[done..done + n].fill(0),
            }
            self.pos += n as u64;
            done += n;
        }
        Ok(done)
    }
}

impl Write for SparseFile {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let mut done = 0;
        while done < buf.len() {
            let (block, offset) = (self.pos / 512, (self.pos % 512) as usize);
            let n = (512 - offset).min(buf.len() - done);
            let data = &buf[done..done + n];
            if let Some(stored) = self.blocks.get_mut(&block) {
                stored[offset..offset + n].copy_from_slice(data);
                if stored.iter().all(|&b| b == 0) {
                    self.blocks.remove(&block);
                }
            } else if data.iter().any(|&b| b != 0) {
                let mut stored = vec![0; 512];
                stored[offset..offset + n].copy_from_slice(data);
                self.blocks.insert(block, stored);
            }
            self.pos += n as u64;
            done += n;
        }
        self.len.set(self.len.get().max(self.pos));
        Ok(done)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Seek for SparseFile {
    fn seek(&mut self, pos: SeekFrom) -> io::Result<u64> {
        self.pos = match pos {
            SeekFrom::Start(pos) => pos,
            SeekFrom::End(delta) => (self.len.get() as i64 + delta) as u64,
            SeekFrom::Current(delta) => (self.pos as i64 + delta) as u64,
        };
        Ok(self.pos)
    }
}

/// A new file, and a handle on its length.
fn create(version: Version) -> (CompoundFile<SparseFile>, Rc<Cell<u64>>) {
    let file = SparseFile::default();
    let len = file.len.clone();
    let comp = CompoundFile::create_with_version(version, file).unwrap();
    (comp, len)
}

fn stream_len(comp: &mut CompoundFile<SparseFile>, name: &str) -> u64 {
    comp.open_stream(name).unwrap().len()
}

fn reopen_strict(comp: CompoundFile<SparseFile>) -> CompoundFile<SparseFile> {
    let mut file = comp.into_inner();
    file.pos = 0;
    CompoundFile::open_strict(file).unwrap()
}

/// The largest stream Windows writes into a new version 3 file fills it to
/// exactly 0x7FFF0200 bytes; one more sector does not fit.
#[test]
fn a_file_grows_up_to_the_limit() {
    let largest = 2_130_508_800;
    let (mut comp, len) = create(Version::V3);
    comp.create_stream("Big").unwrap().set_len(largest).unwrap();
    comp.flush().unwrap();
    assert_eq!(len.get(), LIMIT);

    let error =
        comp.open_stream("Big").unwrap().set_len(largest + 1).unwrap_err();
    // One more sector takes a new FAT sector as well.
    assert_eq!(
        error.to_string(),
        format!(
            "The compound file is too large: a version 3 file can be at most \
             {} bytes long, and this change would make it {} bytes long",
            LIMIT,
            LIMIT + 1024
        )
    );

    let mut comp = reopen_strict(comp);
    assert_eq!(stream_len(&mut comp, "Big"), largest);
    assert_eq!(len.get(), LIMIT);
}

/// A write that would pass the limit writes nothing, so the stream and the
/// file stay as they were.
#[test]
fn a_write_past_the_limit_changes_nothing() {
    let (mut comp, len) = create(Version::V3);
    comp.create_stream("Big").unwrap().set_len(2_100_000_000).unwrap();
    comp.flush().unwrap();
    let file_len = len.get();

    let mut stream = comp.open_stream("Big").unwrap();
    stream.seek(SeekFrom::End(0)).unwrap();
    let error = stream.write_all(&vec![0x55; 64 << 20]).unwrap_err();
    assert!(error.to_string().starts_with("The compound file is too large"));
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();
    assert_eq!(len.get(), file_len);

    let mut comp = reopen_strict(comp);
    assert_eq!(stream_len(&mut comp, "Big"), 2_100_000_000);
}

/// Near the limit, a new stream still fits in sectors that were freed.
#[test]
fn freed_sectors_are_reused_at_the_limit() {
    let largest = 2_130_508_800;
    let (mut comp, len) = create(Version::V3);
    comp.create_stream("Big").unwrap().set_len(largest - 8192).unwrap();
    comp.create_stream("Small").unwrap().set_len(8192).unwrap();
    comp.flush().unwrap();
    assert!(comp.create_stream("More").unwrap().set_len(8192).is_err());

    comp.remove_stream("Small").unwrap();
    comp.create_stream("More").unwrap().set_len(8192).unwrap();
    comp.flush().unwrap();
    assert_eq!(len.get(), LIMIT);
    let mut comp = reopen_strict(comp);
    assert_eq!(stream_len(&mut comp, "More"), 8192);
}

/// MS-CFB limits version 3 files to 2 GB; Windows opens longer ones.
#[test]
fn strict_rejects_a_version_3_file_over_2_gb() {
    let (mut comp, len) = create(Version::V3);
    comp.create_stream("A").unwrap().write_all(&[0xaa; 8000]).unwrap();
    comp.flush().unwrap();
    let mut file = comp.into_inner();
    len.set((1 << 31) + 512);

    file.pos = 0;
    let error = CompoundFile::open_strict(file).unwrap_err();
    assert_eq!(
        error.to_string(),
        "Version 3 file is 2147484160 bytes long, but a version 3 file can \
         be at most 2 GB (2147483648 bytes)"
    );
}

/// Version 4 files have no such limit.
#[test]
fn version_4_files_grow_past_the_limit() {
    let (mut comp, len) = create(Version::V4);
    comp.create_stream("Big").unwrap().set_len(LIMIT).unwrap();
    comp.flush().unwrap();
    assert!(len.get() > LIMIT);
}

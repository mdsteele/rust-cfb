//! The sector holding file offsets 0x7FFFFF00-0x7FFFFFFF is locked by
//! Windows to coordinate access to the file, so a file that grows past it
//! marks it END_OF_CHAIN and never uses it (MS-CFB section 2.8).

use cfb::{CompoundFile, Version};
use std::cell::Cell;
use std::collections::HashMap;
use std::fmt;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::rc::Rc;

const SECTOR_LEN: u64 = 4096;
const RANGE_LOCK_SECTOR: u32 = (0x7fff_ff00 / SECTOR_LEN - 1) as u32;
const END_OF_CHAIN: u32 = 0xffff_fffe;
const FREE_SECTOR: u32 = 0xffff_ffff;
/// Stream blocks around the one that would land in the range lock sector.
const MARKED: std::ops::Range<u64> = 524_200..524_400;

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

impl SparseFile {
    fn read_u32(&mut self, offset: u64) -> u32 {
        let mut buf = [0; 4];
        self.seek(SeekFrom::Start(offset)).unwrap();
        self.read_exact(&mut buf).unwrap();
        u32::from_le_bytes(buf)
    }

    fn write_u32(&mut self, offset: u64, value: u32) {
        self.seek(SeekFrom::Start(offset)).unwrap();
        self.write_all(&value.to_le_bytes()).unwrap();
    }

    /// The file offset of FAT entry `index` of this version 4 file.
    fn fat_offset(&mut self, index: u32) -> u64 {
        let fat_sector_index = index as u64 / 1024;
        let fat_sector = if fat_sector_index < 109 {
            self.read_u32(76 + 4 * fat_sector_index)
        } else {
            let mut difat_sector = self.read_u32(68);
            let mut entry = fat_sector_index - 109;
            while entry >= 1023 {
                difat_sector = self
                    .read_u32((difat_sector as u64 + 1) * SECTOR_LEN + 4092);
                entry -= 1023;
            }
            self.read_u32((difat_sector as u64 + 1) * SECTOR_LEN + 4 * entry)
        };
        (fat_sector as u64 + 1) * SECTOR_LEN + 4 * (index as u64 % 1024)
    }

    fn fat(&mut self, index: u32) -> u32 {
        let offset = self.fat_offset(index);
        self.read_u32(offset)
    }

    fn set_fat(&mut self, index: u32, value: u32) {
        let offset = self.fat_offset(index);
        self.write_u32(offset, value);
    }

    fn num_sectors(&self) -> u32 {
        (self.len.get() / SECTOR_LEN - 1) as u32
    }

    fn rewind(mut self) -> Self {
        self.pos = 0;
        self
    }
}

/// A version 4 file with stream "Big" of 2.2 GB, whose blocks in `MARKED`
/// start with their block number.
fn past_2_gb() -> SparseFile {
    let mut comp =
        CompoundFile::create_with_version(Version::V4, SparseFile::default())
            .unwrap();
    let mut stream = comp.create_stream("Big").unwrap();
    stream.set_len(540_000 * SECTOR_LEN).unwrap();
    for block in MARKED {
        stream.seek(SeekFrom::Start(block * SECTOR_LEN)).unwrap();
        stream.write_all(&(block as u32 + 1).to_le_bytes()).unwrap();
    }
    stream.flush().unwrap();
    drop(stream);
    comp.flush().unwrap();
    comp.into_inner()
}

fn check_marked_blocks(file: SparseFile) {
    let mut comp = CompoundFile::open(file.rewind()).unwrap();
    let mut stream = comp.open_stream("Big").unwrap();
    assert_eq!(stream.len(), 540_000 * SECTOR_LEN);
    for block in MARKED {
        let mut head = [0; 4];
        stream.seek(SeekFrom::Start(block * SECTOR_LEN)).unwrap();
        stream.read_exact(&mut head).unwrap();
        assert_eq!(u32::from_le_bytes(head), block as u32 + 1);
    }
}

fn strict_error(file: SparseFile) -> String {
    CompoundFile::open_strict(file.rewind()).unwrap_err().to_string()
}

/// Moves the range lock sector into the chain of "Big", in place of
/// sector `replaced`: what an earlier version of this library wrote.
/// Returns the sector the chain goes on to.
fn put_range_lock_in_chain(file: &mut SparseFile, replaced: u32) -> u32 {
    let next = file.fat(replaced);
    let previous = (0..file.num_sectors())
        .find(|&sector| file.fat(sector) == replaced)
        .unwrap();
    file.set_fat(previous, RANGE_LOCK_SECTOR);
    file.set_fat(RANGE_LOCK_SECTOR, next);
    file.set_fat(replaced, FREE_SECTOR);
    next
}

#[test]
fn growing_past_2_gb_skips_the_range_lock_sector() {
    let mut file = past_2_gb();
    assert_eq!(file.fat(RANGE_LOCK_SECTOR), END_OF_CHAIN);
    let pointing = (0..file.num_sectors())
        .filter(|&sector| file.fat(sector) == RANGE_LOCK_SECTOR)
        .count();
    assert_eq!(pointing, 0);
    // Nothing was written in the range lock sector.
    let start = (RANGE_LOCK_SECTOR as u64 + 1) * SECTOR_LEN;
    assert!((start / 512..(start + SECTOR_LEN) / 512)
        .all(|block| !file.blocks.contains_key(&block)));

    let file = CompoundFile::open_strict(file.rewind()).unwrap().into_inner();
    check_marked_blocks(file);
}

#[test]
fn strict_rejects_a_chain_through_the_range_lock_sector() {
    let mut file = past_2_gb();
    let next = put_range_lock_in_chain(&mut file, RANGE_LOCK_SECTOR + 1);
    assert_eq!(
        strict_error(file),
        format!(
            "malformed FAT (range lock sector {} is marked 0x{:08X}, not \
             END_OF_CHAIN)",
            RANGE_LOCK_SECTOR, next
        )
    );
}

#[test]
fn strict_rejects_a_chain_ending_in_the_range_lock_sector() {
    let mut file = past_2_gb();
    let last = (0..file.num_sectors())
        .rev()
        .find(|&sector| file.fat(sector) == END_OF_CHAIN)
        .unwrap();
    put_range_lock_in_chain(&mut file, last);
    assert_eq!(
        strict_error(file),
        format!(
            "stream \"Big\" uses the range lock sector {}",
            RANGE_LOCK_SECTOR
        )
    );
}

/// Under Permissive, a file that uses the range lock sector reads as
/// before, and removing the stream that used it marks it END_OF_CHAIN.
#[test]
fn a_stream_in_the_range_lock_sector_can_be_read_and_removed() {
    let mut file = past_2_gb();
    let replaced = RANGE_LOCK_SECTOR + 1;
    let data = (replaced as u64 + 1) * SECTOR_LEN;
    let mut block = vec![0; SECTOR_LEN as usize];
    file.seek(SeekFrom::Start(data)).unwrap();
    file.read_exact(&mut block).unwrap();
    file.seek(SeekFrom::Start((RANGE_LOCK_SECTOR as u64 + 1) * SECTOR_LEN))
        .unwrap();
    file.write_all(&block).unwrap();
    put_range_lock_in_chain(&mut file, replaced);

    let mut comp = CompoundFile::open(file.rewind()).unwrap();
    comp.remove_stream("Big").unwrap();
    comp.flush().unwrap();
    let mut file = comp.into_inner();
    assert_eq!(file.fat(RANGE_LOCK_SECTOR), END_OF_CHAIN);
    CompoundFile::open_strict(file.rewind()).unwrap();
}

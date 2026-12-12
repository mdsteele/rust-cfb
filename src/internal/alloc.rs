use crate::internal::{
    consts, Chain, Sector, SectorInit, Sectors, Validation, Version,
};
use crate::WriteLeNumber;
use fnv::FnvHashSet;
use std::io::{self, Read, Seek, Write};
use std::mem::size_of;

//===========================================================================//

macro_rules! malformed {
    ($e:expr) => { invalid_data!("Malformed FAT ({})", $e) };
    ($fmt:expr, $($arg:tt)+) => {
        invalid_data!("Malformed FAT ({})", format!($fmt, $($arg)+))
    };
}

//===========================================================================//

/// A wrapper around the sectors of a compound file, providing sector
/// allocation via the FAT and DIFAT.
pub struct Allocator<F> {
    sectors: Sectors<F>,
    difat_sector_ids: Vec<u32>,
    difat: Vec<u32>,
    fat: Vec<u32>,
    free_sectors: Vec<u32>,
    /// The sector IDs of the most recently used chain, keyed by its start
    /// sector.  A `Stream` opens its chain anew for every buffer refill,
    /// and walking a long FAT chain from the start each time made reading
    /// or writing a stream of `n` sectors cost `O(n^2)`.  The list is
    /// handed to the next `Chain` opened for the same start sector, which
    /// gives it back when dropped; any FAT change discards it.
    chain_cache: Option<(u32, Vec<u32>)>,
    /// FAT entries that Permissive validation changed in memory, and that
    /// still hold their old value in the file. They are written before the
    /// FAT is first changed: a pointer left there could otherwise become
    /// valid again once the sector it points at is allocated.
    repaired: Vec<u32>,
    /// The end of FAT entries past the end of the file that were not free
    /// in the file, and that Permissive dropped from the FAT; they are
    /// written as free along with `repaired`. Zero if there are none.
    stale_tail_end: u32,
}

impl<F> Allocator<F> {
    pub fn new(
        sectors: Sectors<F>,
        difat_sector_ids: Vec<u32>,
        difat: Vec<u32>,
        fat: Vec<u32>,
        validation: Validation,
    ) -> io::Result<Allocator<F>> {
        let mut alloc = Allocator {
            sectors,
            difat_sector_ids,
            difat,
            fat,
            free_sectors: Vec::new(),
            chain_cache: None,
            repaired: Vec::new(),
            stale_tail_end: 0,
        };
        alloc.validate(validation)?;
        Ok(alloc)
    }

    pub fn version(&self) -> Version {
        self.sectors.version()
    }

    /// Remembers that FAT entry `index` was repaired in memory. An entry
    /// past the FAT sectors in the file has nowhere to be written; the FAT
    /// is only padded to cover it.
    fn record_repair(&mut self, index: u32) {
        if (index as usize) < self.fat_entries_in_file() {
            self.repaired.push(index);
        }
    }

    /// Notes that the FAT in the file has entries up to `end` that are past
    /// the end of the file and not free; see `stale_tail_end`.
    pub fn set_stale_tail_end(&mut self, end: u32) {
        self.stale_tail_end = end;
    }

    /// The number of FAT entries the FAT sectors in the file hold.
    fn fat_entries_in_file(&self) -> usize {
        self.difat.len() * (self.sectors.sector_len() / size_of::<u32>())
    }

    /// Fails if FAT entry `index` is past the FAT sectors in the file.
    fn check_fat_entry_in_file(&self, index: usize) -> io::Result<()> {
        if index >= self.fat_entries_in_file() {
            invalid_data!(
                "Cannot change FAT entry {}: the FAT sectors in the file \
                 hold only {} entries",
                index,
                self.fat_entries_in_file()
            );
        }
        Ok(())
    }

    pub fn inner(&self) -> &F {
        self.sectors.inner()
    }

    /// The sector holding the range lock bytes (MS-CFB section 2.8).
    fn range_lock_sector_id(&self) -> u32 {
        (consts::RANGE_LOCK_OFFSET / self.sector_len() as u64 - 1) as u32
    }

    /// The range lock sector, if the file goes past it: it must then be
    /// marked `END_OF_CHAIN` in the FAT and not be used.
    pub fn range_lock_sector(&self) -> Option<u32> {
        let sector_id = self.range_lock_sector_id();
        (self.fat.len() as u64 > sector_id as u64 + 1).then_some(sector_id)
    }

    /// The number of entries in the FAT.
    pub fn fat_len(&self) -> usize {
        self.fat.len()
    }

    pub fn sector_len(&self) -> usize {
        self.sectors.sector_len()
    }

    pub fn next(&self, sector_id: u32) -> io::Result<u32> {
        let index = sector_id as usize;
        if index >= self.fat.len() {
            invalid_data!(
                "Found reference to sector {}, but FAT has only {} entries",
                index,
                self.fat.len()
            );
        }
        let next_id = self.fat[index];
        if next_id != consts::END_OF_CHAIN
            && (next_id > consts::MAX_REGULAR_SECTOR
                || next_id as usize >= self.fat.len())
        {
            invalid_data!("next_id ({}) is invalid", next_id);
        }
        Ok(next_id)
    }

    pub fn into_inner(self) -> F {
        self.sectors.into_inner()
    }

    pub fn open_chain(
        &mut self,
        start_sector_id: u32,
        init: SectorInit,
    ) -> io::Result<Chain<'_, F>> {
        match self.chain_cache.take() {
            Some((cached_start, sector_ids))
                if cached_start == start_sector_id =>
            {
                Ok(Chain::from_sector_ids(self, sector_ids, init))
            }
            _ => Chain::new(self, start_sector_id, init),
        }
    }

    /// Remembers the sector IDs of the chain starting at `start_sector_id`
    /// so that the next `open_chain` for it need not walk the FAT again.
    /// The IDs must reflect the current FAT.
    pub(crate) fn cache_chain(
        &mut self,
        start_sector_id: u32,
        sector_ids: Vec<u32>,
    ) {
        debug_assert_eq!(sector_ids.first(), Some(&start_sector_id));
        self.chain_cache = Some((start_sector_id, sector_ids));
    }

    fn validate(&mut self, validation: Validation) -> io::Result<()> {
        if self.fat.len() > self.sectors.num_sectors() as usize {
            if validation.is_strict() {
                malformed!(
                    "FAT has {} entries, but file has only {} sectors",
                    self.fat.len(),
                    self.sectors.num_sectors()
                );
            }
            // Entries past the end of the file describe sectors that aren't
            // there; any chain running into them gets ended below.
            self.fat.truncate(self.sectors.num_sectors() as usize);
        }
        for i in 0..self.difat_sector_ids.len() {
            let difat_sector = self.difat_sector_ids[i];
            let difat_sector_index = difat_sector as usize;
            let Some(sector) = self.fat.get_mut(difat_sector_index) else {
                malformed!(
                    "FAT has {} entries, but DIFAT lists {} as a DIFAT sector",
                    self.fat.len(),
                    difat_sector
                );
            };
            if *sector != consts::DIFAT_SECTOR {
                if validation.is_strict() {
                    malformed!(
                        "DIFAT sector {} is not marked as such in the FAT",
                        difat_sector
                    );
                }
                *sector = consts::DIFAT_SECTOR;
                self.record_repair(difat_sector);
            }
        }
        for i in 0..self.difat.len() {
            let fat_sector = self.difat[i];
            let fat_sector_index = fat_sector as usize;
            let Some(sector) = self.fat.get_mut(fat_sector_index) else {
                malformed!(
                    "FAT has {} entries, but DIFAT lists {} as a FAT sector",
                    self.fat.len(),
                    fat_sector
                );
            };
            if *sector != consts::FAT_SECTOR {
                if validation.is_strict() {
                    malformed!(
                        "FAT sector {} is not marked as such in the FAT",
                        fat_sector
                    );
                }
                *sector = consts::FAT_SECTOR;
                self.record_repair(fat_sector);
            }
        }
        let mut pointees = FnvHashSet::default();
        for from_sector in 0..self.fat.len() {
            let to_sector = self.fat[from_sector];
            if to_sector <= consts::MAX_REGULAR_SECTOR {
                if to_sector as usize >= self.fat.len() {
                    if validation.is_strict() {
                        malformed!(
                            "FAT has {} entries, but sector {} points to {}",
                            self.fat.len(),
                            from_sector,
                            to_sector
                        );
                    }
                    // End the chain here instead, so that only a chain
                    // that actually runs through this sector is affected
                    // (it gets truncated), rather than the whole file.
                    self.fat[from_sector] = consts::END_OF_CHAIN;
                    self.record_repair(from_sector as u32);
                    continue;
                }
                if pointees.contains(&to_sector) {
                    if validation.is_strict() {
                        malformed!("sector {} pointed to twice", to_sector);
                    }
                    // Two chains run into the same sector. End this one
                    // here, as above, so that the chain that got there first
                    // keeps its sectors and only this one is truncated.
                    self.fat[from_sector] = consts::END_OF_CHAIN;
                    self.record_repair(from_sector as u32);
                    continue;
                }
                pointees.insert(to_sector);
            } else if to_sector == consts::INVALID_SECTOR {
                malformed!("0x{:08X} is not a valid FAT entry", to_sector);
            }
        }
        // A sector a chain runs into must be in use as a chain sector.
        for from_sector in 0..self.fat.len() {
            let to_sector = self.fat[from_sector];
            if to_sector > consts::MAX_REGULAR_SECTOR {
                continue;
            }
            match self.fat[to_sector as usize] {
                consts::FREE_SECTOR => {
                    if validation.is_strict() {
                        malformed!(
                            "sector {} points to {}, which is marked free",
                            from_sector,
                            to_sector
                        );
                    }
                    // Keep the sector in the chain that runs into it, as
                    // its last sector, so that it is not handed out again.
                    self.fat[to_sector as usize] = consts::END_OF_CHAIN;
                    self.record_repair(to_sector);
                }
                entry @ (consts::FAT_SECTOR | consts::DIFAT_SECTOR) => {
                    if validation.is_strict() {
                        malformed!(
                            "sector {} points to {}, which is a {} sector",
                            from_sector,
                            to_sector,
                            if entry == consts::FAT_SECTOR {
                                "FAT"
                            } else {
                                "DIFAT"
                            }
                        );
                    }
                    // The sector belongs to the FAT: end the chain before
                    // it, so that writing to the chain cannot change it.
                    self.fat[from_sector] = consts::END_OF_CHAIN;
                    self.record_repair(from_sector as u32);
                }
                _ => {}
            }
        }

        if let Some(sector_id) = self.range_lock_sector() {
            let entry = self.fat[sector_id as usize];
            if entry != consts::END_OF_CHAIN && validation.is_strict() {
                malformed!(
                    "range lock sector {} is marked 0x{:08X}, not \
                     END_OF_CHAIN",
                    sector_id,
                    entry
                );
            }
        }

        // The range lock sector is never handed out, even where a file
        // wrongly marks it free.
        let range_lock_sector_id = self.range_lock_sector_id();
        self.free_sectors.clear();
        // A file can have more sectors than its FAT sectors describe; the
        // FAT is padded with free entries for them, but those entries have
        // nowhere to be written, so the sectors are not handed out.
        let covered = self.fat_entries_in_file();
        for (idx, &entry) in self.fat.iter().enumerate().take(covered) {
            if entry == consts::FREE_SECTOR
                && idx as u32 != range_lock_sector_id
            {
                self.free_sectors.push(idx as u32);
            }
        }

        Ok(())
    }
}

impl<F: Read + Seek> Allocator<F> {
    /// Reads from `offset_within_sector` bytes into sector `sector_id` and
    /// on through the sectors after it in the file; see
    /// `Sectors::read_contiguous`.
    pub fn read_contiguous(
        &mut self,
        sector_id: u32,
        offset_within_sector: u64,
        buf: &mut [u8],
    ) -> io::Result<usize> {
        self.sectors.read_contiguous(sector_id, offset_within_sector, buf)
    }
}

impl<F: Seek> Allocator<F> {
    pub fn seek_within_header(
        &mut self,
        offset_within_header: u64,
    ) -> io::Result<Sector<'_, F>> {
        self.sectors.seek_within_header(offset_within_header)
    }

    pub fn seek_to_sector(
        &mut self,
        sector_id: u32,
    ) -> io::Result<Sector<'_, F>> {
        self.sectors.seek_to_sector(sector_id)
    }

    pub fn seek_within_sector(
        &mut self,
        sector_id: u32,
        offset_within_sector: u64,
    ) -> io::Result<Sector<'_, F>> {
        self.sectors.seek_within_sector(sector_id, offset_within_sector)
    }

    pub fn seek_within_subsector(
        &mut self,
        sector_id: u32,
        subsector_index_within_sector: u32,
        subsector_len: usize,
        offset_within_subsector: u64,
    ) -> io::Result<Sector<'_, F>> {
        let subsector_start =
            subsector_index_within_sector as usize * subsector_len;
        let offset_within_sector =
            subsector_start as u64 + offset_within_subsector;
        let sector = self
            .sectors
            .seek_within_sector(sector_id, offset_within_sector)?;
        Ok(sector.subsector(subsector_start, subsector_len))
    }
}

impl<F: Write + Seek> Allocator<F> {
    /// Allocates a new chain with one sector, and returns the starting sector
    /// number.
    pub fn begin_chain(&mut self, init: SectorInit) -> io::Result<u32> {
        self.allocate_sector(init)
    }

    /// Given the starting sector (or any internal sector) of a chain, extends
    /// the end of that chain by one sector and returns the new sector number,
    /// updating the FAT as necessary.
    pub fn extend_chain(
        &mut self,
        start_sector_id: u32,
        init: SectorInit,
    ) -> io::Result<u32> {
        debug_assert_ne!(start_sector_id, consts::END_OF_CHAIN);
        let mut last_sector_id = start_sector_id;
        loop {
            let next = self.fat[last_sector_id as usize];
            if next == consts::END_OF_CHAIN {
                break;
            }
            last_sector_id = next;
        }
        let new_sector_id = self.allocate_sector(init)?;
        self.set_fat(last_sector_id, new_sector_id)?;
        Ok(new_sector_id)
    }

    /// Writes `buf` starting `offset_within_sector` bytes into sector
    /// `sector_id` and on through the sectors after it in the file; see
    /// `Sectors::write_contiguous`.
    pub fn write_contiguous(
        &mut self,
        sector_id: u32,
        offset_within_sector: u64,
        buf: &[u8],
    ) -> io::Result<usize> {
        self.sectors.write_contiguous(sector_id, offset_within_sector, buf)
    }

    /// Adds `count` sectors to the end of the chain whose last sector is
    /// `last_sector_id` (or starts a new chain, if that is `END_OF_CHAIN`),
    /// and returns their IDs in chain order.  The first `uninit` of them are
    /// not initialized, because the caller is about to overwrite them
    /// completely; the rest are initialized with `init`.
    ///
    /// Doing this for a whole write at once, rather than a sector at a
    /// time, lets the FAT entries of consecutive sectors be written
    /// together.
    pub fn extend_chain_by(
        &mut self,
        last_sector_id: u32,
        count: usize,
        init: SectorInit,
        uninit: usize,
    ) -> io::Result<Vec<u32>> {
        debug_assert!(
            last_sector_id == consts::END_OF_CHAIN
                || self.fat[last_sector_id as usize] == consts::END_OF_CHAIN
        );
        // Refuse the whole change up front, before any sector is taken.
        let appended = count.saturating_sub(self.free_sectors.len());
        self.check_size_limit(appended)?;
        let predicted_len = (cfg!(debug_assertions)
            && self.version() == Version::V3)
            .then(|| self.sectors_after_appending(appended));
        let mut sector_ids = Vec::with_capacity(count);
        for index in 0..count {
            let sector_id = self.take_sector_id()?;
            if index < uninit {
                if sector_id as usize == self.fat.len() - 1
                    && sector_id == self.sectors.num_sectors()
                {
                    self.sectors.reserve_sector(sector_id);
                }
            } else {
                self.sectors.init_sector(sector_id, init)?;
            }
            sector_ids.push(sector_id);
        }
        // Link the new sectors up, writing the FAT entries of each run of
        // consecutive sector IDs in one go.
        let mut start = 0;
        while start < sector_ids.len() {
            let mut end = start + 1;
            while end < sector_ids.len()
                && sector_ids[end] == sector_ids[end - 1] + 1
            {
                end += 1;
            }
            let values: Vec<u32> = (start..end)
                .map(|i| {
                    sector_ids
                        .get(i + 1)
                        .copied()
                        .unwrap_or(consts::END_OF_CHAIN)
                })
                .collect();
            self.set_fat_run(sector_ids[start], &values)?;
            start = end;
        }
        if last_sector_id != consts::END_OF_CHAIN && count > 0 {
            self.set_fat(last_sector_id, sector_ids[0])?;
        }
        if let Some(predicted_len) = predicted_len {
            debug_assert_eq!(self.fat.len() as u64, predicted_len);
        }
        Ok(sector_ids)
    }

    /// Allocates a new entry in the FAT, sets its value to `END_OF_CHAIN`, and
    /// returns the new sector number.
    fn allocate_sector(&mut self, init: SectorInit) -> io::Result<u32> {
        let sector_id = self.take_sector_id()?;
        self.set_fat(sector_id, consts::END_OF_CHAIN)?;
        self.sectors.init_sector(sector_id, init)?;
        Ok(sector_id)
    }

    /// Picks the sector ID for a new sector: a free one if there is one,
    /// otherwise the one past the end of the file (adding a FAT sector
    /// first if the FAT is full).  Its FAT entry is set to `END_OF_CHAIN`
    /// in memory only; the caller writes the entry, and initializes the
    /// sector.
    fn take_sector_id(&mut self) -> io::Result<u32> {
        if let Some(sector_id) = self.free_sectors.pop() {
            self.fat[sector_id as usize] = consts::END_OF_CHAIN;
            return Ok(sector_id);
        }
        self.check_size_limit(1)?;
        if self.fat.len() > self.fat_entries_in_file() {
            invalid_data!(
                "Cannot add a sector: the file has {} sectors, but its FAT \
                 sectors hold only {} entries",
                self.fat.len(),
                self.fat_entries_in_file()
            );
        }
        if self.fat.len() == self.fat_entries_in_file() {
            self.append_fat_sector()?;
        }
        // Growing past the range lock sector allocates it, marked
        // END_OF_CHAIN, as no data may go there (MS-CFB section 2.8).  It is
        // never at a multiple of the FAT entries per sector, so it never
        // needs a FAT sector of its own here.
        let range_lock_sector_id = self.range_lock_sector_id();
        if self.fat.len() == range_lock_sector_id as usize {
            self.sectors
                .init_sector(range_lock_sector_id, SectorInit::Zero)?;
            self.set_fat(range_lock_sector_id, consts::END_OF_CHAIN)?;
        } else if self.fat.get(range_lock_sector_id as usize)
            == Some(&consts::FREE_SECTOR)
        {
            // A file that ended with a free range lock sector.
            self.set_fat(range_lock_sector_id, consts::END_OF_CHAIN)?;
        }
        let new_sector = self.fat.len() as u32;
        self.fat.push(consts::END_OF_CHAIN);
        Ok(new_sector)
    }

    /// Fails if adding `count` sectors at the end of the file, with the FAT
    /// and DIFAT sectors that takes, would make a version 3 file longer than
    /// `consts::MAX_V3_FILE_LEN`.
    fn check_size_limit(&self, count: usize) -> io::Result<()> {
        if self.version() != Version::V3 || count == 0 {
            return Ok(());
        }
        let sector_len = self.sector_len() as u64;
        let file_len = (self.sectors_after_appending(count) + 1) * sector_len;
        if file_len > consts::MAX_V3_FILE_LEN {
            return Err(io::Error::other(format!(
                "The compound file is too large: a version 3 file can be \
                     at most {} bytes long, and this change would make it {} \
                     bytes long",
                consts::MAX_V3_FILE_LEN,
                file_len
            )));
        }
        Ok(())
    }

    /// The number of sectors the file has after `count` sectors are added at
    /// its end, counting the FAT and DIFAT sectors added along the way the
    /// way `take_sector_id` and `append_fat_sector` add them.
    fn sectors_after_appending(&self, count: usize) -> u64 {
        let fat_entries_per_sector =
            (self.sector_len() / size_of::<u32>()) as u64;
        let difat_entries_per_sector = fat_entries_per_sector - 1;
        let mut len = self.fat.len() as u64;
        let mut fat_sectors = self.difat.len() as u64;
        // A FAT sector is added once those in the file are full.
        let mut difat_sectors = self.difat_sector_ids.len() as u64;
        let mut remaining = count as u64;
        while remaining > 0 {
            if len >= fat_sectors * fat_entries_per_sector {
                // A new FAT sector, and a new DIFAT sector to list it in
                // once the header and the DIFAT sectors are full.
                len += 1;
                let difat_index = fat_sectors;
                fat_sectors += 1;
                let header_entries =
                    consts::NUM_DIFAT_ENTRIES_IN_HEADER as u64;
                if difat_index >= header_entries
                    && (difat_index - header_entries)
                        / difat_entries_per_sector
                        >= difat_sectors
                {
                    difat_sectors += 1;
                    len += 1;
                }
            }
            let room = fat_sectors * fat_entries_per_sector - len;
            let taken = room.min(remaining);
            len += taken;
            remaining -= taken;
        }
        len
    }

    /// Sets `self.fat[index..index + values.len()] = values`, and also writes
    /// that change to the underlying file, one write per FAT sector
    /// touched.  The entries must already exist.
    fn set_fat_run(&mut self, index: u32, values: &[u32]) -> io::Result<()> {
        if let Some(count) = values.len().checked_sub(1) {
            self.check_fat_entry_in_file(index as usize + count)?;
        }
        self.write_repaired_fat_entries()?;
        let fat_entries_per_sector =
            self.sectors.sector_len() / size_of::<u32>();
        let mut done = 0;
        while done < values.len() {
            let fat_index = index as usize + done;
            let index_within_sector = fat_index % fat_entries_per_sector;
            let count = (fat_entries_per_sector - index_within_sector)
                .min(values.len() - done);
            let mut bytes = Vec::with_capacity(count * size_of::<u32>());
            for &value in &values[done..done + count] {
                bytes.extend_from_slice(&value.to_le_bytes());
            }
            let fat_sector_id = self.difat[fat_index / fat_entries_per_sector];
            let mut sector = self.sectors.seek_within_sector(
                fat_sector_id,
                (index_within_sector * size_of::<u32>()) as u64,
            )?;
            sector.write_all(&bytes)?;
            self.fat[fat_index..fat_index + count]
                .copy_from_slice(&values[done..done + count]);
            done += count;
        }
        Ok(())
    }

    /// Adds a new sector to the FAT chain at the end of the file, and updates
    /// the FAT and DIFAT accordingly.
    fn append_fat_sector(&mut self) -> io::Result<()> {
        // Add a new FAT sector to the end of the file.
        let new_fat_sector_id = self.fat.len() as u32;
        self.sectors.init_sector(new_fat_sector_id, SectorInit::Fat)?;

        // Record this new FAT sector in the DIFAT and in the FAT itself.
        let difat_index = self.difat.len();
        self.difat.push(new_fat_sector_id);
        self.set_fat(new_fat_sector_id, consts::FAT_SECTOR)?;
        debug_assert_eq!(self.fat.len(), new_fat_sector_id as usize + 1);

        // Write DIFAT changes to file.
        if difat_index < consts::NUM_DIFAT_ENTRIES_IN_HEADER {
            // This DIFAT entry goes in the file header.
            let offset = 76 + 4 * difat_index as u64;
            let mut header = self.sectors.seek_within_header(offset)?;
            header.write_le_u32(new_fat_sector_id)?;
        } else {
            // This DIFAT entry goes in a DIFAT sector.
            let difat_entries_per_sector = (self.sector_len() - 4) / 4;
            let difat_sector_index = (difat_index
                - consts::NUM_DIFAT_ENTRIES_IN_HEADER)
                / difat_entries_per_sector;
            if difat_sector_index >= self.difat_sector_ids.len() {
                // Add a new DIFAT sector to the end of the file.
                let new_difat_sector_id = self.fat.len() as u32;
                self.sectors
                    .init_sector(new_difat_sector_id, SectorInit::Difat)?;
                // Record this new DIFAT sector in the FAT.
                self.set_fat(new_difat_sector_id, consts::DIFAT_SECTOR)?;
                // Add this sector to the end of the DIFAT chain.
                if let Some(&last_sector_id) = self.difat_sector_ids.last() {
                    let offset = self.sector_len() as u64 - 4;
                    let mut sector = self
                        .sectors
                        .seek_within_sector(last_sector_id, offset)?;
                    sector.write_le_u32(new_difat_sector_id)?;
                }
                self.difat_sector_ids.push(new_difat_sector_id);
                // Update DIFAT chain fields in header.
                let mut header = self.sectors.seek_within_header(68)?;
                header.write_le_u32(self.difat_sector_ids[0])?;
                header.write_le_u32(self.difat_sector_ids.len() as u32)?;
            }
            // Write the new entry into the DIFAT sector.
            let difat_sector_id = self.difat_sector_ids[difat_sector_index];
            let index_within_difat_sector = difat_index
                - consts::NUM_DIFAT_ENTRIES_IN_HEADER
                - difat_sector_index * difat_entries_per_sector;
            let mut sector = self.sectors.seek_within_sector(
                difat_sector_id,
                4 * index_within_difat_sector as u64,
            )?;
            sector.write_le_u32(new_fat_sector_id)?;
        }

        // Update length of FAT chain in header.
        let mut header = self.sectors.seek_within_header(44)?;
        header.write_le_u32(self.difat.len() as u32)?;
        Ok(())
    }

    /// Sets the given sector to point to `END_OF_CHAIN`, and deallocates all
    /// subsequent sectors in the chain.
    pub fn free_chain_after(&mut self, sector_id: u32) -> io::Result<()> {
        let next = self.next(sector_id)?;
        self.set_fat(sector_id, consts::END_OF_CHAIN)?;
        self.free_chain(next)?;
        Ok(())
    }

    /// Given the start sector of a chain, deallocates the entire chain.
    pub fn free_chain(&mut self, start_sector_id: u32) -> io::Result<()> {
        let mut sector_id = start_sector_id;
        while sector_id != consts::END_OF_CHAIN {
            let next = self.next(sector_id)?;
            self.free_sector(sector_id)?;
            sector_id = next;
        }
        Ok(())
    }

    /// Deallocates the specified sector.
    fn free_sector(&mut self, sector_id: u32) -> io::Result<()> {
        if self.fat.get(sector_id as usize) == Some(&consts::FREE_SECTOR) {
            invalid_input!("sector {} freed twice", sector_id);
        }
        if sector_id == self.range_lock_sector_id() {
            // A file that wrongly used the range lock sector: release it
            // the way it should have been all along.
            self.set_fat(sector_id, consts::END_OF_CHAIN)?;
            return Ok(());
        }
        self.set_fat(sector_id, consts::FREE_SECTOR)?;
        self.free_sectors.push(sector_id);
        // TODO: Truncate FAT if last FAT sector is now all free.
        Ok(())
    }

    /// Sets `self.fat[index] = value`, and also writes that change to the
    /// underlying file.  The `index` must be <= `self.fat.len()`.
    fn set_fat(&mut self, index: u32, value: u32) -> io::Result<()> {
        self.chain_cache = None;
        debug_assert!(index as usize <= self.fat.len());
        self.check_fat_entry_in_file(index as usize)?;
        self.write_repaired_fat_entries()?;
        self.write_fat_entry(index, value)?;
        let index = index as usize;
        if index == self.fat.len() {
            self.fat.push(value);
        } else {
            self.fat[index] = value;
        }
        Ok(())
    }

    /// Writes the FAT entries that validation repaired in memory, and frees
    /// the stale tail, the first time this is called. An entry leaves the
    /// list only once written, so after an error the next call goes on.
    fn write_repaired_fat_entries(&mut self) -> io::Result<()> {
        while let Some(&index) = self.repaired.last() {
            self.write_fat_entry(index, self.fat[index as usize])?;
            self.repaired.pop();
        }
        // Entries below the FAT's length are in use, or about to be
        // written by the caller.
        while self.stale_tail_end as usize > self.fat.len() {
            let index = self.stale_tail_end - 1;
            self.write_fat_entry(index, consts::FREE_SECTOR)?;
            self.stale_tail_end = index;
        }
        self.stale_tail_end = 0;
        Ok(())
    }

    /// Writes `value` to FAT entry `index` in the underlying file only.
    fn write_fat_entry(&mut self, index: u32, value: u32) -> io::Result<()> {
        let index = index as usize;
        let fat_entries_per_sector =
            self.sectors.sector_len() / size_of::<u32>();
        let fat_sector_id = self.difat[index / fat_entries_per_sector];
        let offset_within_sector = 4 * (index % fat_entries_per_sector) as u64;
        let mut sector = self
            .sectors
            .seek_within_sector(fat_sector_id, offset_within_sector)?;
        sector.write_le_u32(value)
    }

    /// Flushes all changes to the underlying file.
    pub fn flush(&mut self) -> io::Result<()> {
        self.sectors.flush()
    }
}

//===========================================================================//

#[cfg(test)]
mod tests {
    use super::Allocator;
    use crate::internal::{
        consts, Chain, SectorInit, Sectors, Validation, Version,
    };
    use std::io::Cursor;

    fn make_sectors(
        version: Version,
        num_sectors: usize,
    ) -> Sectors<Cursor<Vec<u8>>> {
        let data_len = (num_sectors + 1) * version.sector_len();
        Sectors::new(version, data_len as u64, Cursor::new(vec![0; data_len]))
    }

    fn make_allocator(
        difat: Vec<u32>,
        fat: Vec<u32>,
        validation: Validation,
    ) -> Allocator<Cursor<Vec<u8>>> {
        Allocator::new(
            make_sectors(Version::V3, fat.len()),
            vec![],
            difat,
            fat,
            validation,
        )
        .unwrap()
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (FAT has 3 entries, but file has only 2 \
                    sectors)"
    )]
    fn fat_longer_than_file() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 2, consts::END_OF_CHAIN];
        let sectors = make_sectors(Version::V3, 2);
        Allocator::new(sectors, vec![], difat, fat, Validation::Strict)
            .unwrap();
    }

    #[test]
    fn fat_longer_than_file_permissive() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 2, consts::END_OF_CHAIN];
        let sectors = make_sectors(Version::V3, 2);
        // The entry past the end is dropped, and the chain that ran into it
        // ends where the file does.
        let mut allocator = Allocator::new(
            sectors,
            vec![],
            difat,
            fat,
            Validation::Permissive,
        )
        .unwrap();
        assert_eq!(
            allocator.fat,
            vec![consts::FAT_SECTOR, consts::END_OF_CHAIN]
        );
        allocator.validate(Validation::Strict).unwrap();
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (FAT has 2 entries, but DIFAT lists 3 as \
                    a DIFAT sector)"
    )]
    fn difat_sector_out_of_range() {
        let difat_sectors = vec![3];
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, consts::END_OF_CHAIN];
        let sectors = make_sectors(Version::V3, fat.len());
        Allocator::new(sectors, difat_sectors, difat, fat, Validation::Strict)
            .unwrap();
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (DIFAT sector 1 is not marked as such in \
                    the FAT)"
    )]
    fn difat_sector_not_marked_in_fat_strict() {
        let difat_sectors = vec![1];
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, consts::END_OF_CHAIN];
        let sectors = make_sectors(Version::V3, fat.len());
        Allocator::new(sectors, difat_sectors, difat, fat, Validation::Strict)
            .unwrap();
    }

    #[test]
    fn difat_sector_not_marked_in_fat_permissive() {
        let difat_sectors = vec![1];
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, consts::END_OF_CHAIN];
        let sectors = make_sectors(Version::V3, fat.len());
        // Marking the DIFAT sector as END_OF_CHAIN instead of DIFAT_SECTOR is
        // a spec violation, but is tolerated under Permissive validation.
        let mut allocator = Allocator::new(
            sectors,
            difat_sectors,
            difat,
            fat,
            Validation::Permissive,
        )
        .unwrap();
        // We should repair the FAT entry, and the resulting Allocator should
        // now pass Strict validation.
        assert_eq!(allocator.fat[1], consts::DIFAT_SECTOR);
        allocator.validate(Validation::Strict).unwrap();
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (FAT has 2 entries, but DIFAT lists 3 as a \
                    FAT sector)"
    )]
    fn fat_sector_out_of_range() {
        let difat = vec![0, 3];
        let fat = vec![consts::FAT_SECTOR, consts::END_OF_CHAIN];
        make_allocator(difat, fat, Validation::Permissive);
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (FAT sector 1 is not marked as such in the \
                    FAT)"
    )]
    fn fat_sector_not_marked_in_fat_strict() {
        let difat = vec![0, 1];
        let fat = vec![consts::FAT_SECTOR, consts::END_OF_CHAIN];
        make_allocator(difat, fat, Validation::Strict);
    }

    // Regression test for https://github.com/mdsteele/rust-cfb/issues/30
    #[test]
    fn fat_sector_not_marked_in_fat_permissive() {
        let difat = vec![0, 1];
        let fat = vec![consts::FAT_SECTOR, consts::END_OF_CHAIN];
        // Marking the second FAT sector as END_OF_CHAIN instead of FAT_SECTOR
        // is a spec violation, but is tolerated under Permissive validation.
        let mut allocator = make_allocator(difat, fat, Validation::Permissive);
        // We should repair the FAT entry, and the resulting Allocator should
        // now pass Strict validation.
        assert_eq!(allocator.fat[1], consts::FAT_SECTOR);
        allocator.validate(Validation::Strict).unwrap();
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (FAT has 2 entries, but sector 1 points to \
                    2)"
    )]
    fn pointee_out_of_range_strict() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 2];
        make_allocator(difat, fat, Validation::Strict);
    }

    #[test]
    fn pointee_out_of_range_permissive() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 2];
        // A FAT entry pointing past the end of the file is a spec violation,
        // but is tolerated under Permissive validation.
        let mut allocator = make_allocator(difat, fat, Validation::Permissive);
        // We should repair the FAT entry by ending the chain there, and the
        // resulting Allocator should now pass Strict validation.
        assert_eq!(allocator.fat[1], consts::END_OF_CHAIN);
        allocator.validate(Validation::Strict).unwrap();
    }

    #[test]
    fn chain_cache_follows_the_fat() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 2, 3, consts::END_OF_CHAIN];
        let mut alloc = make_allocator(difat, fat, Validation::Strict);
        assert_eq!(alloc.chain_cache, None);

        // Dropping a chain leaves its sector list behind for the next open.
        let chain = alloc.open_chain(1, SectorInit::Zero).unwrap();
        assert_eq!(chain.sector_ids(), &[1, 2, 3]);
        drop(chain);
        assert_eq!(alloc.chain_cache, Some((1, vec![1, 2, 3])));

        // A chain that grew hands back the grown list.
        let mut chain = alloc.open_chain(1, SectorInit::Zero).unwrap();
        chain.set_len(4 * 512).unwrap();
        assert_eq!(chain.sector_ids(), &[1, 2, 3, 4]);
        drop(chain);
        assert_eq!(alloc.chain_cache, Some((1, vec![1, 2, 3, 4])));
        let chain = Chain::new(&mut alloc, 1, SectorInit::Zero).unwrap();
        assert_eq!(chain.sector_ids(), &[1, 2, 3, 4]);
        drop(chain);

        // A chain that shrank hands back the shortened list.
        let mut chain = alloc.open_chain(1, SectorInit::Zero).unwrap();
        chain.set_len(2 * 512).unwrap();
        assert_eq!(chain.sector_ids(), &[1, 2]);
        drop(chain);
        assert_eq!(alloc.chain_cache, Some((1, vec![1, 2])));
        let chain = Chain::new(&mut alloc, 1, SectorInit::Zero).unwrap();
        assert_eq!(chain.sector_ids(), &[1, 2]);
        drop(chain);

        // Opening a different chain does not use the cached one.
        let start = alloc.begin_chain(SectorInit::Zero).unwrap();
        let chain = alloc.open_chain(start, SectorInit::Zero).unwrap();
        assert_eq!(chain.sector_ids(), &[start]);
        drop(chain);
        assert_eq!(alloc.chain_cache, Some((start, vec![start])));

        // Any FAT change from outside a chain discards the cache.
        alloc.free_chain(1).unwrap();
        assert_eq!(alloc.chain_cache, None);

        // A freed chain leaves nothing behind.
        let chain = alloc.open_chain(start, SectorInit::Zero).unwrap();
        chain.free().unwrap();
        assert_eq!(alloc.chain_cache, None);
        assert_eq!(alloc.fat[start as usize], consts::FREE_SECTOR);
    }

    #[test]
    #[should_panic(expected = "Malformed FAT (sector 3 pointed to twice)")]
    fn double_pointee_strict() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 3, 3, consts::END_OF_CHAIN];
        make_allocator(difat, fat, Validation::Strict);
    }

    #[test]
    fn double_pointee_permissive() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 3, 3, consts::END_OF_CHAIN];
        // The second chain into sector 3 is ended where it would have joined
        // the first, and the result passes Strict validation.
        let mut allocator = make_allocator(difat, fat, Validation::Permissive);
        assert_eq!(allocator.fat[1], 3);
        assert_eq!(allocator.fat[2], consts::END_OF_CHAIN);
        allocator.validate(Validation::Strict).unwrap();
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (sector 1 points to 2, which is marked free)"
    )]
    fn free_pointee_strict() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 2, consts::FREE_SECTOR];
        make_allocator(difat, fat, Validation::Strict);
    }

    #[test]
    fn free_pointee_permissive() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 2, consts::FREE_SECTOR];
        // Sector 2 stays in the chain that runs into it, as its last
        // sector, and is not handed out again.
        let mut allocator = make_allocator(difat, fat, Validation::Permissive);
        assert_eq!(allocator.fat[1], 2);
        assert_eq!(allocator.fat[2], consts::END_OF_CHAIN);
        assert!(allocator.free_sectors.is_empty());
        allocator.validate(Validation::Strict).unwrap();
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (sector 1 points to 0, which is a FAT \
                    sector)"
    )]
    fn fat_sector_pointee_strict() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 0];
        make_allocator(difat, fat, Validation::Strict);
    }

    #[test]
    fn fat_sector_pointee_permissive() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, 0];
        // The chain ends before the FAT sector.
        let mut allocator = make_allocator(difat, fat, Validation::Permissive);
        assert_eq!(allocator.fat[1], consts::END_OF_CHAIN);
        allocator.validate(Validation::Strict).unwrap();
    }

    #[test]
    #[should_panic(
        expected = "Malformed FAT (0xFFFFFFFB is not a valid FAT entry)"
    )]
    fn invalid_pointee() {
        let difat = vec![0];
        let fat = vec![consts::FAT_SECTOR, consts::INVALID_SECTOR];
        make_allocator(difat, fat, Validation::Permissive);
    }
}

//===========================================================================//

#[cfg(test)]
mod repair_tests {
    use super::Allocator;
    use crate::internal::{consts, SectorInit, Sectors, Validation, Version};
    use std::io::Cursor;

    /// A V3 file whose FAT holds `fat`, in the sectors `difat` lists, with
    /// `difat_sectors` as DIFAT sectors; the bytes in the file are zero.
    fn make_allocator(
        difat_sectors: Vec<u32>,
        difat: Vec<u32>,
        fat: Vec<u32>,
    ) -> Allocator<Cursor<Vec<u8>>> {
        let version = Version::V3;
        let data_len = (fat.len() + 1) * version.sector_len();
        let sectors = Sectors::new(
            version,
            data_len as u64,
            Cursor::new(vec![0; data_len]),
        );
        Allocator::new(
            sectors,
            difat_sectors,
            difat,
            fat,
            Validation::Permissive,
        )
        .unwrap()
    }

    /// FAT entry `index` as the file holds it; FAT sector 0 only.
    fn entry_in_file(
        allocator: &Allocator<Cursor<Vec<u8>>>,
        index: usize,
    ) -> u32 {
        let bytes = allocator.inner().get_ref();
        let offset = 512 + 4 * index;
        let mut word = [0; 4];
        word.copy_from_slice(&bytes[offset..offset + 4]);
        u32::from_le_bytes(word)
    }

    /// Repairs are kept until the FAT first changes, then written once.
    #[test]
    fn repairs_are_written_on_the_first_change() {
        // Sector 1 points past the end of the FAT; sector 2 is the DIFAT
        // sector, not marked as such.
        let fat = vec![
            consts::FAT_SECTOR,
            5,
            consts::END_OF_CHAIN,
            consts::FREE_SECTOR,
        ];
        let mut allocator = make_allocator(vec![2], vec![0], fat);
        assert_eq!(allocator.fat[1], consts::END_OF_CHAIN);
        assert_eq!(allocator.fat[2], consts::DIFAT_SECTOR);
        let mut repaired = allocator.repaired.clone();
        repaired.sort_unstable();
        assert_eq!(repaired, vec![1, 2]);

        // Reading writes nothing.
        allocator.next(1).unwrap();
        allocator.open_chain(1, SectorInit::Zero).unwrap();
        assert_eq!(entry_in_file(&allocator, 1), 0);
        assert_eq!(entry_in_file(&allocator, 2), 0);

        let sector = allocator.begin_chain(SectorInit::Zero).unwrap();
        assert_eq!(sector, 3);
        assert!(allocator.repaired.is_empty());
        assert_eq!(entry_in_file(&allocator, 1), consts::END_OF_CHAIN);
        assert_eq!(entry_in_file(&allocator, 2), consts::DIFAT_SECTOR);
        assert_eq!(entry_in_file(&allocator, 3), consts::END_OF_CHAIN);
    }

    /// A FAT sector whose own entry is past the FAT sectors in the file
    /// (the FAT is padded to cover it) is marked in memory, with nothing
    /// to write.
    #[test]
    fn a_repair_past_the_fat_in_the_file_is_not_recorded() {
        let mut fat = vec![consts::FREE_SECTOR; 130];
        fat[1] = consts::END_OF_CHAIN;
        let mut allocator = make_allocator(vec![], vec![129], fat);
        assert_eq!(allocator.fat[129], consts::FAT_SECTOR);
        assert!(allocator.repaired.is_empty());
        allocator.free_chain(1).unwrap();
    }
}

#[cfg(test)]
mod extend_tests {
    use super::Allocator;
    use crate::internal::{consts, SectorInit, Sectors, Validation, Version};
    use crate::ReadLeNumber;
    use std::io::{Cursor, Read};

    /// A V3 file with one FAT sector (sector 0) and nothing else.
    fn make_allocator() -> Allocator<Cursor<Vec<u8>>> {
        let version = Version::V3;
        let data_len = 2 * version.sector_len();
        let mut data = vec![0u8; data_len];
        let mut fat_bytes = Vec::new();
        for i in 0..128u32 {
            let entry =
                if i == 0 { consts::FAT_SECTOR } else { consts::FREE_SECTOR };
            fat_bytes.extend_from_slice(&entry.to_le_bytes());
        }
        data[512..1024].copy_from_slice(&fat_bytes);
        let sectors =
            Sectors::new(version, data_len as u64, Cursor::new(data));
        Allocator::new(
            sectors,
            vec![],
            vec![0],
            vec![consts::FAT_SECTOR],
            Validation::Strict,
        )
        .unwrap()
    }

    /// Reads the FAT back from the file, as a reader would.
    fn fat_on_disk(allocator: &mut Allocator<Cursor<Vec<u8>>>) -> Vec<u32> {
        let mut fat = Vec::new();
        for &fat_sector in allocator.difat.clone().iter() {
            let mut sector = allocator.seek_to_sector(fat_sector).unwrap();
            for _ in 0..128 {
                fat.push(sector.read_le_u32().unwrap());
            }
        }
        fat.truncate(allocator.fat.len());
        fat
    }

    fn chain_of(
        allocator: &Allocator<Cursor<Vec<u8>>>,
        start: u32,
    ) -> Vec<u32> {
        let mut ids = vec![];
        let mut id = start;
        while id != consts::END_OF_CHAIN {
            ids.push(id);
            id = allocator.next(id).unwrap();
        }
        ids
    }

    #[test]
    fn extends_a_new_chain_in_one_run() {
        let mut allocator = make_allocator();
        let ids = allocator
            .extend_chain_by(consts::END_OF_CHAIN, 5, SectorInit::Zero, 3)
            .unwrap();
        assert_eq!(ids, vec![1, 2, 3, 4, 5]);
        assert_eq!(chain_of(&allocator, 1), ids);
        assert_eq!(fat_on_disk(&mut allocator), allocator.fat);
        // The uninitialized sectors are part of the file, and the
        // initialized ones are zero.
        assert_eq!(allocator.sectors.num_sectors(), 6);
        let mut sector = allocator.seek_to_sector(5).unwrap();
        let mut buf = vec![0xFF; 512];
        sector.read_exact(&mut buf).unwrap();
        assert!(buf.iter().all(|&b| b == 0));
    }

    #[test]
    fn extends_an_existing_chain_through_free_sectors() {
        let mut allocator = make_allocator();
        let first = allocator
            .extend_chain_by(consts::END_OF_CHAIN, 3, SectorInit::Zero, 0)
            .unwrap();
        let other = allocator
            .extend_chain_by(consts::END_OF_CHAIN, 4, SectorInit::Zero, 0)
            .unwrap();
        assert_eq!(other, vec![4, 5, 6, 7]);
        allocator.free_chain(other[0]).unwrap();
        // The freed sectors are reused, last freed first, then the file
        // grows again; every step is linked in order.
        let more = allocator
            .extend_chain_by(*first.last().unwrap(), 6, SectorInit::Zero, 6)
            .unwrap();
        assert_eq!(more, vec![7, 6, 5, 4, 8, 9]);
        let mut expected = first.clone();
        expected.extend(more);
        assert_eq!(chain_of(&allocator, 1), expected);
        assert_eq!(fat_on_disk(&mut allocator), allocator.fat);
        assert_eq!(allocator.sectors.num_sectors(), 10);
    }

    #[test]
    fn extends_across_fat_sectors() {
        let mut allocator = make_allocator();
        // 300 sectors need three FAT sectors, which get allocated in the
        // middle of the chain and are skipped by it.
        let ids = allocator
            .extend_chain_by(consts::END_OF_CHAIN, 300, SectorInit::Zero, 0)
            .unwrap();
        assert_eq!(chain_of(&allocator, ids[0]), ids);
        assert_eq!(allocator.difat.len(), 3);
        for &fat_sector in &allocator.difat {
            assert!(!ids.contains(&fat_sector));
            assert_eq!(allocator.fat[fat_sector as usize], consts::FAT_SECTOR);
        }
        assert_eq!(fat_on_disk(&mut allocator), allocator.fat);
    }
}

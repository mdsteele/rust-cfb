//! Files whose sibling trees are not in the name order the spec requires:
//! Strict rejects them, Permissive reads them, and the first change to such
//! a storage puts its tree in order, so the written file passes Strict.

use cfb::{CompoundFile, Version};
use std::io::{self, Cursor, Read, Write};

/// A version 3 file, whose sectors are 512 bytes.
fn create() -> CompoundFile<Cursor<Vec<u8>>> {
    CompoundFile::create_with_version(Version::V3, Cursor::new(Vec::new()))
        .unwrap()
}

/// The sector length of the file: 512 bytes in version 3, 4096 in 4.
fn sector_len(bytes: &[u8]) -> usize {
    1 << u16::from_le_bytes([bytes[30], bytes[31]])
}

const DIR_ENTRY_LEN: usize = 128;
const NO_STREAM: u32 = 0xffff_ffff;
const RED: u8 = 0;
const BLACK: u8 = 1;

fn read_u32(bytes: &[u8], offset: usize) -> u32 {
    let mut word = [0; 4];
    word.copy_from_slice(&bytes[offset..offset + 4]);
    u32::from_le_bytes(word)
}

fn write_u32(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn find_entry(bytes: &[u8], count: u32, name: &str) -> u32 {
    (0..count)
        .find(|&id| entry_name(bytes, id) == name)
        .unwrap_or_else(|| panic!("no entry {:?}", name))
}

/// The name of directory entry `stream_id`.
fn entry_name(bytes: &[u8], stream_id: u32) -> String {
    let offset = dir_entry_offset(bytes, stream_id);
    let len = u16::from_le_bytes([bytes[offset + 64], bytes[offset + 65]]);
    if len < 2 {
        return String::new();
    }
    let units: Vec<u16> = bytes[offset..offset + len as usize - 2]
        .chunks(2)
        .map(|c| u16::from_le_bytes([c[0], c[1]]))
        .collect();
    String::from_utf16(&units).unwrap()
}

/// Offset in the file of directory entry `stream_id`, following the
/// directory chain through the FAT (which is one sector in these files).
fn dir_entry_offset(bytes: &[u8], stream_id: u32) -> usize {
    let sector_len = sector_len(bytes);
    let per_sector = (sector_len / DIR_ENTRY_LEN) as u32;
    let fat_sector = read_u32(bytes, 76) as usize;
    let mut sector = read_u32(bytes, 48);
    for _ in 0..stream_id / per_sector {
        sector = read_u32(
            bytes,
            (fat_sector + 1) * sector_len + 4 * sector as usize,
        );
    }
    (sector as usize + 1) * sector_len
        + (stream_id % per_sector) as usize * DIR_ENTRY_LEN
}

/// Sets the child pointer of `stream_id`, and the sibling pointers and
/// color of each `(id, left, right, color)`.
fn relink(
    bytes: &mut [u8],
    parent: (u32, u32),
    nodes: &[(u32, u32, u32, u8)],
) {
    let offset = dir_entry_offset(bytes, parent.0);
    write_u32(bytes, offset + 76, parent.1);
    for &(id, left, right, color) in nodes {
        let offset = dir_entry_offset(bytes, id);
        bytes[offset + 67] = color;
        write_u32(bytes, offset + 68, left);
        write_u32(bytes, offset + 72, right);
    }
}

fn read_stream(
    comp: &mut CompoundFile<Cursor<Vec<u8>>>,
    path: &str,
) -> Vec<u8> {
    let mut data = Vec::new();
    comp.open_stream(path).unwrap().read_to_end(&mut data).unwrap();
    data
}

fn walked_names(
    comp: &CompoundFile<Cursor<Vec<u8>>>,
    path: &str,
) -> Vec<String> {
    comp.read_storage(path).unwrap().map(|e| e.name().to_string()).collect()
}

fn open_strict_error(bytes: Vec<u8>) -> String {
    match CompoundFile::open_strict(Cursor::new(bytes)) {
        Ok(_) => panic!("Strict accepted a misordered sibling tree"),
        Err(error) => {
            assert_eq!(error.kind(), io::ErrorKind::InvalidData);
            error.to_string()
        }
    }
}

const DSI: &str = "\u{5}DocumentSummaryInformation";
const SI: &str = "\u{5}SummaryInformation";

/// The layout of https://github.com/mdsteele/rust-cfb/issues/104: the
/// long "\u{5}DocumentSummaryInformation" is the left sibling of the short
/// "Workbook", though names sort by length first.
fn issue_104_file() -> Vec<u8> {
    let mut comp = create();
    for (name, data) in [("Workbook", b"book"), (DSI, b"docs"), (SI, b"summ")]
    {
        comp.create_stream(name).unwrap().write_all(data).unwrap();
    }
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();
    let workbook = find_entry(&bytes, 4, "Workbook");
    let dsi = find_entry(&bytes, 4, DSI);
    let si = find_entry(&bytes, 4, SI);
    relink(
        &mut bytes,
        (0, workbook),
        &[
            (workbook, dsi, si, BLACK),
            (dsi, NO_STREAM, NO_STREAM, BLACK),
            (si, NO_STREAM, NO_STREAM, BLACK),
        ],
    );
    bytes
}

#[test]
fn strict_rejects_misordered_siblings() {
    let error = open_strict_error(issue_104_file());
    assert!(error.contains("name ordering"), "{}", error);
}

#[test]
fn permissive_reads_misordered_siblings() {
    let mut comp = CompoundFile::open(Cursor::new(issue_104_file())).unwrap();
    assert_eq!(read_stream(&mut comp, "Workbook"), b"book");
    assert_eq!(read_stream(&mut comp, DSI), b"docs");
    assert_eq!(read_stream(&mut comp, SI), b"summ");
    let mut names = walked_names(&comp, "/");
    names.sort();
    assert_eq!(names, [DSI, SI, "Workbook"]);
}

/// Opening and reading writes nothing, even with a file that could be
/// written to.
#[test]
fn reading_leaves_the_file_unchanged() {
    let original = issue_104_file();
    let mut comp = CompoundFile::open(Cursor::new(original.clone())).unwrap();
    read_stream(&mut comp, "Workbook");
    let _ = walked_names(&comp, "/");
    comp.flush().unwrap();
    assert_eq!(comp.into_inner().into_inner(), original);
}

/// Read under Permissive, change, write, and the file passes Strict.
#[test]
fn creating_a_stream_puts_the_tree_in_order() {
    let mut comp = CompoundFile::open(Cursor::new(issue_104_file())).unwrap();
    comp.create_stream("New").unwrap().write_all(b"new").unwrap();
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(walked_names(&comp, "/"), vec!["New", "Workbook", SI, DSI]);
    assert_eq!(read_stream(&mut comp, "Workbook"), b"book");
    assert_eq!(read_stream(&mut comp, DSI), b"docs");
    assert_eq!(read_stream(&mut comp, SI), b"summ");
    assert_eq!(read_stream(&mut comp, "New"), b"new");
}

#[test]
fn removing_a_stream_puts_the_tree_in_order() {
    for removed in ["Workbook", DSI, SI] {
        let mut comp =
            CompoundFile::open(Cursor::new(issue_104_file())).unwrap();
        comp.remove_stream(removed).unwrap();
        comp.flush().unwrap();
        let bytes = comp.into_inner().into_inner();

        let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
        let expected: Vec<&str> = ["Workbook", SI, DSI]
            .iter()
            .copied()
            .filter(|&name| name != removed)
            .collect();
        assert_eq!(walked_names(&comp, "/"), expected, "removed {removed:?}");
        assert!(!comp.exists(removed));
        for name in expected {
            assert_eq!(read_stream(&mut comp, name).len(), 4);
        }
    }
}

/// Writing a stream's data doesn't change any sibling tree, so it leaves a
/// misordered tree as it is.
#[test]
fn writing_stream_data_keeps_the_tree() {
    let mut comp = CompoundFile::open(Cursor::new(issue_104_file())).unwrap();
    comp.open_stream("Workbook").unwrap().write_all(b"BOOK").unwrap();
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();
    open_strict_error(bytes.clone());
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    assert_eq!(read_stream(&mut comp, "Workbook"), b"BOOK");
}

/// A file with storage "/Dir" holding "b", "a" and "c", where "c" is the
/// right sibling of "a" and "a" the left sibling of "b": each node is in
/// order with its own children, but "c" is in the left subtree of "b".
/// A stream "/Other" sits next to "/Dir".
fn grandchild_misordered_file() -> (Vec<u8>, u32) {
    let mut comp = create();
    comp.create_storage("/Dir").unwrap();
    for name in ["a", "b", "c"] {
        let mut stream = comp.create_stream(format!("/Dir/{name}")).unwrap();
        stream.write_all(name.as_bytes()).unwrap();
    }
    comp.create_stream("/Other").unwrap().write_all(b"other").unwrap();
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();
    let count = 6;
    let dir = find_entry(&bytes, count, "Dir");
    let [a, b, c] = ["a", "b", "c"].map(|n| find_entry(&bytes, count, n));
    relink(
        &mut bytes,
        (dir, b),
        &[
            (b, a, NO_STREAM, BLACK),
            (a, NO_STREAM, c, BLACK),
            (c, NO_STREAM, NO_STREAM, RED),
        ],
    );
    (bytes, dir)
}

#[test]
fn misordering_below_a_grandparent_is_found() {
    let (bytes, _) = grandchild_misordered_file();
    let error = open_strict_error(bytes.clone());
    assert!(error.contains(r#"name ordering, "c" vs "b""#), "{}", error);

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    for name in ["a", "b", "c"] {
        assert_eq!(
            read_stream(&mut comp, &format!("/Dir/{name}")),
            name.as_bytes()
        );
    }
    comp.create_stream("/Dir/d").unwrap();
    // Searching the tree as it was would look for "c" right of "b".
    comp.remove_stream("/Dir/c").unwrap();
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();

    let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(walked_names(&comp, "/Dir"), vec!["a", "b", "d"]);
    assert_eq!(read_stream(&mut comp, "/Dir/b"), b"b");
}

/// A change to another storage leaves a misordered tree, and its entries,
/// as they are.
#[test]
fn other_storages_are_left_alone() {
    let (bytes, dir) = grandchild_misordered_file();
    let entries = |bytes: &[u8]| -> Vec<Vec<u8>> {
        ["a", "b", "c"]
            .map(|n| {
                let offset = dir_entry_offset(bytes, find_entry(bytes, 6, n));
                bytes[offset..offset + DIR_ENTRY_LEN].to_vec()
            })
            .to_vec()
    };
    let dir_child =
        |bytes: &[u8]| read_u32(bytes, dir_entry_offset(bytes, dir) + 76);
    let before = entries(&bytes);

    let mut comp = CompoundFile::open(Cursor::new(bytes.clone())).unwrap();
    comp.remove_stream("/Other").unwrap();
    comp.create_stream("/Another").unwrap();
    comp.flush().unwrap();
    let changed = comp.into_inner().into_inner();
    assert_eq!(entries(&changed), before);
    assert_eq!(dir_child(&changed), dir_child(&bytes));
    let error = open_strict_error(changed);
    assert!(error.contains("name ordering"), "{}", error);
}

/// Removing an entry can move another entry into its slot. When that is a
/// storage with a misordered tree, the tree is still put in order before
/// the storage is changed.
#[test]
fn a_moved_storage_is_still_repaired() {
    let mut comp = create();
    comp.create_stream("/bb").unwrap();
    comp.create_storage("/aa").unwrap();
    comp.create_stream("/cc").unwrap();
    for name in ["x", "y", "z"] {
        comp.create_stream(format!("/aa/{name}")).unwrap();
    }
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();
    let count = 7;
    let [aa, bb, cc, x, y, z] = ["aa", "bb", "cc", "x", "y", "z"]
        .map(|n| find_entry(&bytes, count, n));
    // "bb" at the top of the root's tree, between "aa" and "cc", so that
    // removing it moves "aa" into its slot; "aa" has "x" < "z" < "y" with
    // "y" to the left of "x".
    relink(
        &mut bytes,
        (0, bb),
        &[
            (bb, aa, cc, BLACK),
            (aa, NO_STREAM, NO_STREAM, BLACK),
            (cc, NO_STREAM, NO_STREAM, BLACK),
        ],
    );
    relink(
        &mut bytes,
        (aa, x),
        &[
            (x, y, z, BLACK),
            (y, NO_STREAM, NO_STREAM, BLACK),
            (z, NO_STREAM, NO_STREAM, BLACK),
        ],
    );
    open_strict_error(bytes.clone());

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    comp.remove_stream("/bb").unwrap();
    comp.create_stream("/aa/w").unwrap();
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();

    let comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(walked_names(&comp, "/"), vec!["aa", "cc"]);
    assert_eq!(walked_names(&comp, "/aa"), vec!["w", "x", "y", "z"]);
}

/// Two entries with the same name break the order too, but no order tells
/// them apart: Permissive reads the file, and refuses to change the
/// storage holding them rather than lose one.
#[test]
fn a_storage_with_duplicate_names_cannot_be_changed() {
    let mut comp = create();
    comp.create_storage("/Dir").unwrap();
    for name in ["a", "b", "c"] {
        comp.create_stream(format!("/Dir/{name}")).unwrap();
    }
    comp.create_stream("/Other").unwrap();
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();
    let count = 6;
    let dir = find_entry(&bytes, count, "Dir");
    let [a, b, c] = ["a", "b", "c"].map(|n| find_entry(&bytes, count, n));
    // Rename "c" to "B".
    let offset = dir_entry_offset(&bytes, c);
    bytes[offset] = b'B';
    relink(
        &mut bytes,
        (dir, b),
        &[
            (b, a, NO_STREAM, BLACK),
            (a, NO_STREAM, c, BLACK),
            (c, NO_STREAM, NO_STREAM, RED),
        ],
    );
    open_strict_error(bytes.clone());

    let mut comp = CompoundFile::open(Cursor::new(bytes.clone())).unwrap();
    assert!(comp.is_stream("/Dir/a"));
    assert!(comp.is_stream("/Dir/b"));
    let error = comp.create_stream("/Dir/d").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("more than one entry"), "{}", error);
    let error = comp.remove_stream("/Dir/a").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    // Other storages can still be changed.
    comp.remove_stream("/Other").unwrap();
    comp.flush().unwrap();
    let changed = comp.into_inner().into_inner();
    let mut comp = CompoundFile::open(Cursor::new(changed)).unwrap();
    assert!(comp.is_stream("/Dir/a"));
    assert!(!comp.exists("/Dir/d"));
    assert!(!comp.exists("/Other"));
    let _ = read_stream(&mut comp, "/Dir/b");
}

/// "/Dir" holds "a", "b" and "B", 8192 bytes each, with "B" in the left
/// subtree of "b"; "/Keep" is a stream next to it.
fn duplicate_names_with_data() -> Vec<u8> {
    let mut comp = create();
    comp.create_storage("/Dir").unwrap();
    for (name, byte) in [("a", 0xaa), ("b", 0xbb), ("c", 0xcc)] {
        let mut stream = comp.create_stream(format!("/Dir/{}", name)).unwrap();
        stream.write_all(&[byte; 8192]).unwrap();
    }
    comp.create_stream("/Keep").unwrap().write_all(&[0x11; 8192]).unwrap();
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();
    let count = 6;
    let dir = find_entry(&bytes, count, "Dir");
    let [a, b, c] = ["a", "b", "c"].map(|n| find_entry(&bytes, count, n));
    let offset = dir_entry_offset(&bytes, c);
    bytes[offset] = b'B';
    relink(
        &mut bytes,
        (dir, b),
        &[
            (b, a, NO_STREAM, BLACK),
            (a, NO_STREAM, c, BLACK),
            (c, NO_STREAM, NO_STREAM, RED),
        ],
    );
    bytes
}

/// A refused removal leaves the stream's data where it was: its sectors
/// are not freed, so a new stream can't take them.
#[test]
fn a_refused_removal_keeps_the_streams_data() {
    let mut comp =
        CompoundFile::open(Cursor::new(duplicate_names_with_data())).unwrap();
    let error = comp.remove_stream("/Dir/a").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    comp.create_stream("/New").unwrap().write_all(&[0x22; 8192]).unwrap();
    assert_eq!(read_stream(&mut comp, "/Dir/a"), vec![0xaa; 8192]);
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    assert_eq!(read_stream(&mut comp, "/Dir/a"), vec![0xaa; 8192]);
    assert_eq!(read_stream(&mut comp, "/New"), vec![0x22; 8192]);
    comp.remove_stream("/New").unwrap();
}

/// `remove_storage_all` over a tree holding a storage that can't be
/// changed fails before it removes anything.
#[test]
fn remove_storage_all_fails_before_removing_anything() {
    let original = duplicate_names_with_data();
    for path in ["/Dir", "/"] {
        let mut comp =
            CompoundFile::open(Cursor::new(original.clone())).unwrap();
        let error = comp.remove_storage_all(path).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData, "{}", path);
        assert_eq!(read_stream(&mut comp, "/Dir/a"), vec![0xaa; 8192]);
        assert_eq!(read_stream(&mut comp, "/Keep"), vec![0x11; 8192]);
        comp.flush().unwrap();
        let bytes = comp.into_inner().into_inner();
        let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
        assert_eq!(read_stream(&mut comp, "/Dir/a"), vec![0xaa; 8192]);
        assert_eq!(read_stream(&mut comp, "/Keep"), vec![0x11; 8192]);
    }
}

/// `remove_storage_all` over misordered trees puts them in order and
/// removes everything.
#[test]
fn remove_storage_all_removes_misordered_trees() {
    let (bytes, _) = grandchild_misordered_file();
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    comp.remove_storage_all("/Dir").unwrap();
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();
    let comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(walked_names(&comp, "/"), vec!["Other"]);
}

/// Copying a file with a misordered tree gives a file in order, without
/// changing the source.
#[test]
fn copy_to_writes_the_trees_in_order() {
    let (bytes, _) = grandchild_misordered_file();
    let mut comp = CompoundFile::open(Cursor::new(bytes.clone())).unwrap();
    let copy = comp.copy_to(Cursor::new(Vec::new())).unwrap();
    let copy = copy.into_inner().into_inner();
    assert_eq!(comp.into_inner().into_inner(), bytes);

    let mut comp = CompoundFile::open_strict(Cursor::new(copy)).unwrap();
    assert_eq!(walked_names(&comp, "/Dir"), vec!["a", "b", "c"]);
    for name in ["a", "b", "c"] {
        let path = format!("/Dir/{}", name);
        assert_eq!(read_stream(&mut comp, &path), name.as_bytes());
    }
    assert_eq!(read_stream(&mut comp, "/Other"), b"other");
}

/// Creating or removing a storage is a change like any other.
#[test]
fn storages_as_the_first_change() {
    let (bytes, _) = grandchild_misordered_file();
    let mut comp = CompoundFile::open(Cursor::new(bytes.clone())).unwrap();
    comp.create_storage("/Dir/Sub").unwrap();
    comp.flush().unwrap();
    let created = comp.into_inner().into_inner();
    let comp = CompoundFile::open_strict(Cursor::new(created)).unwrap();
    assert_eq!(walked_names(&comp, "/Dir"), vec!["a", "b", "c", "Sub"]);

    // Storages "a", "b" and "c", misordered the same way: removing one is
    // the first change.
    let mut comp = create();
    comp.create_storage("/Dir").unwrap();
    for name in ["a", "b", "c"] {
        comp.create_storage(format!("/Dir/{}", name)).unwrap();
    }
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();
    let count = 5;
    let dir = find_entry(&bytes, count, "Dir");
    let [a, b, c] = ["a", "b", "c"].map(|n| find_entry(&bytes, count, n));
    relink(
        &mut bytes,
        (dir, b),
        &[
            (b, a, NO_STREAM, BLACK),
            (a, NO_STREAM, c, BLACK),
            (c, NO_STREAM, NO_STREAM, RED),
        ],
    );
    open_strict_error(bytes.clone());
    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    comp.remove_storage("/Dir/c").unwrap();
    comp.flush().unwrap();
    let removed = comp.into_inner().into_inner();
    let comp = CompoundFile::open_strict(Cursor::new(removed)).unwrap();
    assert_eq!(walked_names(&comp, "/Dir"), vec!["a", "b"]);
}

/// Names that a byte-wise sort puts in another order than the spec's,
/// which compares names in upper case: "B" sorts before "a" by bytes, but
/// after it in the spec.
#[test]
fn names_misordered_by_case() {
    let mut comp = create();
    for name in ["a", "B"] {
        comp.create_stream(name).unwrap().write_all(name.as_bytes()).unwrap();
    }
    comp.flush().unwrap();
    let mut bytes = comp.into_inner().into_inner();
    let [a, upper_b] = ["a", "B"].map(|n| find_entry(&bytes, 3, n));
    relink(
        &mut bytes,
        (0, a),
        &[
            (a, upper_b, NO_STREAM, BLACK),
            (upper_b, NO_STREAM, NO_STREAM, RED),
        ],
    );
    let error = open_strict_error(bytes.clone());
    assert!(error.contains(r#"name ordering, "B" vs "a""#), "{}", error);

    let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
    assert_eq!(read_stream(&mut comp, "/b"), b"B");
    comp.create_stream("A2").unwrap();
    comp.flush().unwrap();
    let bytes = comp.into_inner().into_inner();
    let comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
    assert_eq!(walked_names(&comp, "/"), vec!["a", "B", "A2"]);
}

/// A misordered storage with many entries, spread over several directory
/// sectors, in both versions: the rebuilt tree passes Strict.
#[test]
fn large_misordered_trees_in_both_versions() {
    for version in [Version::V3, Version::V4] {
        let count = 70;
        let mut comp = CompoundFile::create_with_version(
            version,
            Cursor::new(Vec::new()),
        )
        .unwrap();
        let names: Vec<String> =
            (0..count).map(|i| format!("Item{:02}", i)).collect();
        for name in &names {
            let mut stream = comp.create_stream(name).unwrap();
            stream.write_all(name.as_bytes()).unwrap();
        }
        comp.flush().unwrap();
        let mut bytes = comp.into_inner().into_inner();
        let ids: Vec<u32> = names
            .iter()
            .map(|name| find_entry(&bytes, count as u32 + 1, name))
            .collect();
        // Chain the entries as left siblings in ascending order.
        let nodes: Vec<(u32, u32, u32, u8)> = ids
            .iter()
            .enumerate()
            .map(|(i, &id)| {
                let left = ids.get(i + 1).copied().unwrap_or(NO_STREAM);
                (id, left, NO_STREAM, BLACK)
            })
            .collect();
        relink(&mut bytes, (0, ids[0]), &nodes);
        open_strict_error(bytes.clone());

        let mut comp = CompoundFile::open(Cursor::new(bytes)).unwrap();
        comp.create_stream("Item").unwrap();
        comp.flush().unwrap();
        let bytes = comp.into_inner().into_inner();

        let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
        let mut expected = vec!["Item".to_string()];
        expected.extend(names.iter().cloned());
        assert_eq!(walked_names(&comp, "/"), expected, "{:?}", version);
        for name in &names {
            assert_eq!(read_stream(&mut comp, name), name.as_bytes());
        }
    }
}

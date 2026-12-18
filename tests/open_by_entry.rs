//! Entries can be opened and removed whatever their names are.  The spec
//! only rules out `/`, `\`, `:` and `!`, so a name can be `.`, `..` or empty,
//! as Windows allows too; a path can't lead to those.

use cfb::{CompoundFile, Entry};
use std::io::{Cursor, ErrorKind, Read, Write};

type Comp = CompoundFile<Cursor<Vec<u8>>>;

fn create(streams: &[&str]) -> Comp {
    let mut comp = CompoundFile::create(Cursor::new(Vec::new())).unwrap();
    for path in streams {
        let parent = std::path::Path::new(path).parent().unwrap();
        comp.create_storage_all(parent).unwrap();
        comp.create_stream(path).unwrap().write_all(path.as_bytes()).unwrap();
    }
    comp
}

/// The paths the streams of `file_with_odd_names` were created with, which
/// is also what they hold, in the order `walk` gives.
const ALL: [&str; 7] =
    ["/0", "/1", "/b", "/22", "/dir/0/b", "/dir/1/b", "/dir/22/b"];

/// A file with the streams in `ALL`, where every `0` was then renamed to
/// an empty name, every `1` to `.` and every `22` to `..`.
fn file_with_odd_names() -> Comp {
    let comp = create(&ALL);
    let mut bytes = comp.into_inner().into_inner();
    // Rename the entries in place, which keeps their order.
    for (old, new) in [("0", ""), ("1", "."), ("22", "..")] {
        let field = |name: &str| {
            let mut field = [0; 66];
            for (i, byte) in name.bytes().enumerate() {
                field[2 * i] = byte;
            }
            field[64] = 2 * (name.len() as u8 + 1);
            field
        };
        let mut found = 0;
        for entry in bytes.chunks_mut(128) {
            if entry.starts_with(&field(old)) {
                entry[..66].copy_from_slice(&field(new));
                found += 1;
            }
        }
        assert!(found > 0);
    }
    CompoundFile::open_strict(Cursor::new(bytes)).unwrap()
}

fn read(comp: &mut Comp, entry: &Entry) -> String {
    let mut data = String::new();
    comp.open_entry(entry).unwrap().read_to_string(&mut data).unwrap();
    data
}

fn read_all(comp: &mut Comp) -> Vec<String> {
    let entries: Vec<Entry> = comp.walk().collect();
    let streams = entries.iter().filter(|entry| entry.is_stream());
    streams.map(|entry| read(comp, entry)).collect()
}

#[test]
fn open_entries_with_odd_names() {
    let mut comp = file_with_odd_names();
    assert_eq!(read_all(&mut comp), ALL);

    // A path still goes up a level at "..".
    let mut data = String::new();
    let mut stream = comp.open_stream("/dir/../b").unwrap();
    stream.read_to_string(&mut data).unwrap();
    assert_eq!(data, "/b");
}

#[test]
fn remove_entries_with_odd_names() {
    for removed in ALL {
        let mut comp = file_with_odd_names();
        let entries: Vec<Entry> = comp.walk().collect();
        let entry = entries
            .iter()
            .find(|entry| {
                entry.is_stream() && read(&mut comp, entry) == removed
            })
            .unwrap();
        comp.remove_entry(entry).unwrap();
        let bytes = comp.into_inner().into_inner();
        let mut comp = CompoundFile::open_strict(Cursor::new(bytes)).unwrap();
        let expected: Vec<&str> =
            ALL.iter().copied().filter(|&path| path != removed).collect();
        assert_eq!(read_all(&mut comp), expected);
    }
}

/// Removing an entry can move others to another place in the directory;
/// entries read before that still stand for the same objects.
#[test]
fn entries_stay_valid_after_removals() {
    let mut comp = file_with_odd_names();
    let entries: Vec<Entry> = comp.walk().collect();
    let odd: Vec<(Entry, String)> = entries
        .iter()
        .filter(|entry| entry.is_stream())
        .map(|entry| (entry.clone(), read(&mut comp, entry)))
        .collect();
    for (i, (entry, _)) in odd.iter().enumerate() {
        comp.remove_entry(entry).unwrap();
        let error = comp.open_entry(entry).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::NotFound);
        for (entry, data) in &odd[i + 1..] {
            assert_eq!(&read(&mut comp, entry), data);
        }
    }
    for entry in entries.iter().rev().filter(|entry| entry.is_storage()) {
        assert_eq!(comp.remove_entry(entry).is_err(), entry.is_root());
    }
    assert_eq!(comp.walk().count(), 1);

    // Scattered names, so that most removals move another entry.
    let paths: Vec<String> =
        (0..60).map(|i| format!("/dir{}/{:02}", i % 2, i * 7 % 60)).collect();
    let paths: Vec<&str> = paths.iter().map(String::as_str).collect();
    let mut comp = create(&paths);
    let streams: Vec<Entry> =
        comp.walk().filter(|entry| entry.is_stream()).collect();
    for i in 0..streams.len() {
        // In an order that is neither the names' nor its reverse.
        let removed = i * 37 % 60;
        comp.remove_entry(&streams[removed]).unwrap();
        for left in (i + 1..60).map(|i| i * 37 % 60) {
            let entry = &streams[left];
            assert_eq!(
                read(&mut comp, entry),
                entry.path().to_str().unwrap().replace('\\', "/")
            );
        }
    }
}

#[test]
fn entries_from_every_source() {
    let mut comp = create(&["/a/b/c", "/a/d"]);
    let sources: Vec<Entry> = vec![
        comp.entry("/a/b/c").unwrap(),
        comp.entry("a/d/../b/c").unwrap(),
        comp.read_storage("/a/b").unwrap().next().unwrap(),
        comp.walk_storage("/a/b").unwrap().last().unwrap(),
        comp.walk_storage("/a/b/c").unwrap().next().unwrap(),
    ];
    for _ in 0..2 {
        for entry in &sources {
            assert_eq!(read(&mut comp, entry), "/a/b/c");
        }
        // From here on, the entries are found by name.
        comp.create_stream("/x").unwrap();
        comp.remove_stream("/x").unwrap();
    }
    for entry in [comp.root_entry(), comp.read_root_storage().next().unwrap()]
    {
        let error = comp.open_entry(&entry).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidInput);
        let error = comp.remove_entry(&entry).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidInput);
    }

    // An entry of another file only stands for what has the same names.
    let mut other = create(&["/a/b/x", "/a/b/c"]);
    other.open_stream("/a/b/c").unwrap().write_all(b"other!").unwrap();
    assert_eq!(read(&mut other, &sources[2]), "other!");
}

/// Follows `names` down from the root.
fn descend(comp: &Comp, names: &[&str]) -> Option<Entry> {
    names
        .iter()
        .try_fold(comp.root_entry(), |entry, name| comp.child(&entry, name))
}

#[test]
fn find_children_by_name() {
    let mut comp = file_with_odd_names();
    let expected: [(&[&str], &str); 7] = [
        (&[""], "/0"),
        (&["."], "/1"),
        (&["b"], "/b"),
        (&[".."], "/22"),
        (&["dir", "", "b"], "/dir/0/b"),
        (&["DIR", ".", "B"], "/dir/1/b"),
        (&["dir", "..", "b"], "/dir/22/b"),
    ];
    let found: Vec<Entry> = expected
        .iter()
        .map(|(names, _)| descend(&comp, names).unwrap())
        .collect();
    for _ in 0..2 {
        for (entry, (_, data)) in found.iter().zip(expected) {
            assert_eq!(read(&mut comp, entry), data);
        }
        // From here on, the entries are found by name.
        comp.create_stream("/x").unwrap();
        comp.remove_stream("/x").unwrap();
    }
    let walked: Vec<Entry> = comp.walk().collect();
    for entry in &found {
        assert!(walked
            .iter()
            .any(|e| e.path().as_os_str() == entry.path().as_os_str()));
    }

    for names in [
        &["nope"][..],
        &["dir/b"],
        &["/dir"],
        &["dir\\b"],
        &["b", "b"],
        &["dir", "b"],
    ] {
        assert!(descend(&comp, names).is_none(), "{:?}", names);
    }
    // A storage that came from a path or from `walk` works as well.
    let dir = comp.entry("/dir").unwrap();
    let dots = comp.child(&dir, "..").unwrap();
    let walked = walked.iter().find(|entry| entry.name() == "dir").unwrap();
    assert!(comp.child(walked, "..").is_some());
    let b = comp.child(&dots, "b").unwrap();
    comp.remove_entry(&b).unwrap();
    assert!(comp.child(&dots, "b").is_none());
    comp.remove_entry(&dots).unwrap();
    assert!(comp.child(&dots, "b").is_none());
    assert!(comp.child(&dir, "").is_some());
}

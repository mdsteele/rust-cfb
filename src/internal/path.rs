use std::cmp::Ordering;
use std::io;
use std::path::{Component, Path, PathBuf};

// ========================================================================= //

const MAX_NAME_LEN: usize = 31;

/// The characters the Windows compound file implementation (ole32)
/// uppercases when it compares names, and what it uppercases them to, sorted.
/// All are in the Basic Multilingual Plane, so each is one UTF-16 code unit.  Generated from what ole32 does by `uppercase_generation`
/// below; every other code unit, including each half of a surrogate pair,
/// is its own uppercase.
static UPPERCASE: &[(char, char)] = &include!("uppercase.txt");

/// Converts a UTF-16 code unit to uppercase the way ole32 does when it
/// compares names.
fn uppercase_unit(unit: u16) -> u16 {
    if unit < 0x80 {
        return (unit as u8).to_ascii_uppercase() as u16;
    }
    // Every character in the table is a single UTF-16 code unit.
    match UPPERCASE
        .binary_search_by_key(&(unit as u32), |&(lower, _)| lower as u32)
    {
        Ok(index) => UPPERCASE[index].1 as u16,
        Err(_) => unit,
    }
}

/// The key under which a name is indexed: two names get the same key
/// exactly when `compare_names` calls them equal.
pub fn name_key(name: &str) -> Vec<u16> {
    name.encode_utf16().map(uppercase_unit).collect()
}

/// Compares two directory entry names the way ole32 does: shorter names
/// (in UTF-16 code units) first, then code unit by code unit, each converted
/// to uppercase by `uppercase_unit` (i.e. [shortlex
/// order](https://en.wikipedia.org/wiki/Shortlex_order), rather than
/// dictionary order).
pub fn compare_names(name1: &str, name2: &str) -> Ordering {
    // This ASCII fast-path is important for performance.
    // We saw a 10x speedup for many small streams when comparing pure ascii names.
    // Make sure you run the write benchmark before and after changing this code
    // to not introduce regressions.
    if name1.is_ascii() && name2.is_ascii() {
        match name1.len().cmp(&name2.len()) {
            Ordering::Equal => {
                for (left, right) in name1.bytes().zip(name2.bytes()) {
                    let left = left.to_ascii_uppercase();
                    let right = right.to_ascii_uppercase();
                    match left.cmp(&right) {
                        Ordering::Equal => {}
                        other => return other,
                    }
                }
                Ordering::Equal
            }
            other => other,
        }
    } else {
        match name1.encode_utf16().count().cmp(&name2.encode_utf16().count()) {
            Ordering::Equal => {
                let n1 = name1.encode_utf16().map(uppercase_unit);
                let n2 = name2.encode_utf16().map(uppercase_unit);
                n1.cmp(n2)
            }
            other => other,
        }
    }
}

/// Converts a storage/stream name to UTF-16, or returns an error if the name
/// is invalid.
pub fn validate_name(name: &str) -> io::Result<Vec<u16>> {
    let name_utf16: Vec<u16> =
        name.encode_utf16().take(MAX_NAME_LEN + 1).collect();
    if name_utf16.len() > MAX_NAME_LEN {
        invalid_input!(
            "object name cannot be more than {} UTF-16 code units (was {})",
            MAX_NAME_LEN,
            name.encode_utf16().count()
        );
    }
    for &chr in &['/', '\\', ':', '!'] {
        if name.contains(chr) {
            invalid_input!("object name cannot contain {} character", chr);
        }
    }
    Ok(name_utf16)
}

// ========================================================================= //

/// Given a path within a compound file, turns it into a list of child names
/// descending from the root.  Returns an error if the name is invalid.
pub fn name_chain_from_path(path: &Path) -> io::Result<Vec<&str>> {
    let mut names: Vec<&str> = Vec::new();
    for component in path.components() {
        match component {
            Component::Prefix(_) => {
                invalid_input!("invalid path (must not have prefix)");
            }
            Component::RootDir => names.clear(),
            Component::CurDir => {}
            Component::ParentDir => {
                if names.pop().is_none() {
                    invalid_input!("invalid path (must be within root)");
                }
            }
            Component::Normal(osstr) => match osstr.to_str() {
                Some(name) => names.push(name),
                None => invalid_input!("non UTF-8 path"),
            },
        }
    }
    Ok(names)
}

pub fn path_from_name_chain(names: &[&str]) -> PathBuf {
    let mut path = PathBuf::from("/");
    for name in names {
        path.push(name);
    }
    path
}

// ========================================================================= //

#[cfg(test)]
mod tests {
    use super::{
        compare_names, name_chain_from_path, path_from_name_chain,
        validate_name, UPPERCASE,
    };
    use std::cmp::Ordering;
    use std::path::{Path, PathBuf};

    #[test]
    fn name_ordering() {
        assert_eq!(compare_names("foobar", "FOOBAR"), Ordering::Equal);
        assert_eq!(compare_names("foo", "barfoo"), Ordering::Less);
        assert_eq!(compare_names("Foo", "bar"), Ordering::Greater);
        // testcases from real .doc files
        assert_eq!(
            compare_names(
                "ÖÇÔÍÒÄÁØÐÔÞ3×ÆXVÔÄHMDQ==",
                "ßYÜ0MÈÝEÄÄÂKÏÓÉDÀP5ÃÝA=="
            ),
            Ordering::Less
        );
        assert_eq!(
            compare_names(
                "É1EDAÉNÅPUOÈÒKÔÓCÓÇÇPÐ==",
                "ßÕFÆRDÜÐNÔCÄ2PKQÃFAFMA=="
            ),
            Ordering::Less
        );
        assert_eq!(
            compare_names(
                "ÜL43ÁMÆÛÏEKZÅYWÚÓVDÙÄÀ==",
                "ßQÑ52Ç4ÅÁÔÂFÛCWCÙÂNË5Q=="
            ),
            Ordering::Less
        );
    }

    /// Cases where ole32 differs from Unicode's own uppercase mapping.
    #[test]
    fn name_ordering_follows_ole32() {
        assert_eq!(compare_names("é", "É"), Ordering::Equal);
        assert_eq!(compare_names("ÿ", "Ÿ"), Ordering::Equal);
        assert_eq!(compare_names("σ", "Σ"), Ordering::Equal);
        assert_eq!(compare_names("ς", "Σ"), Ordering::Equal);
        // Uppercased by Unicode, but not by ole32.
        assert_ne!(compare_names("µ", "Μ"), Ordering::Equal);
        assert_ne!(compare_names("ı", "I"), Ordering::Equal);
        assert_ne!(compare_names("ß", "ẞ"), Ordering::Equal);
        assert_ne!(compare_names("ꭰ", "Ꭰ"), Ordering::Equal);
        assert_ne!(compare_names("ꙁ", "Ꙁ"), Ordering::Equal);
        // ole32 compares UTF-16 code units, and leaves surrogates alone.
        assert_ne!(compare_names("𐐨", "𐐀"), Ordering::Equal);
        assert_eq!(
            compare_names("\u{10000}", "\u{e000}\u{e000}"),
            Ordering::Less
        );
        assert_eq!(
            compare_names("\u{1f600}", "\u{d7ff}\u{d7ff}"),
            Ordering::Greater
        );
    }

    #[test]
    fn uppercase_table_is_sorted() {
        assert!(UPPERCASE.windows(2).all(|pair| pair[0].0 < pair[1].0));
    }

    #[test]
    fn short_name_is_valid() {
        assert_eq!(
            validate_name("Foobar").unwrap(),
            vec![70, 111, 111, 98, 97, 114]
        );
    }

    #[test]
    #[should_panic(
        expected = "object name cannot be more than 31 UTF-16 code units \
                    (was 35)"
    )]
    fn long_name_is_invalid() {
        validate_name("ThisNameIsMostDefinitelyMuchTooLong").unwrap();
    }

    #[test]
    #[should_panic(expected = "object name cannot contain / character")]
    fn name_with_slash_is_invalid() {
        validate_name("foo/bar").unwrap();
    }

    #[test]
    fn absolute_path_is_valid() {
        assert_eq!(
            name_chain_from_path(Path::new("/foo/bar/baz/")).unwrap(),
            vec!["foo", "bar", "baz"]
        );
    }

    #[test]
    fn relative_path_is_valid() {
        assert_eq!(
            name_chain_from_path(Path::new("foo/bar/baz")).unwrap(),
            vec!["foo", "bar", "baz"]
        );
    }

    #[test]
    fn path_with_parents_is_valid() {
        assert_eq!(
            name_chain_from_path(Path::new("foo/bar/../baz")).unwrap(),
            vec!["foo", "baz"]
        );
    }

    #[test]
    #[should_panic(expected = "invalid path (must be within root)")]
    fn parent_of_root_is_invalid() {
        name_chain_from_path(Path::new("foo/../../baz")).unwrap();
    }

    #[test]
    fn canonical_path_is_absolute() {
        let path = Path::new("foo/bar/../baz");
        let names = name_chain_from_path(path).unwrap();
        assert_eq!(path_from_name_chain(&names), PathBuf::from("/foo/baz"));
    }

    /// The directory holding the output of `tools/ole32-names/probe.cs`.
    fn probe_dir() -> PathBuf {
        PathBuf::from(std::env::var("CFB_OLE32_NAMES").expect(
            "set CFB_OLE32_NAMES to the output directory of \
             tools/ole32-names/probe.cs",
        ))
    }

    /// The pairs in `equal.txt`: each character ole32 refused, and the
    /// character it found in its place.
    fn probe_equal_pairs(dir: &Path) -> Vec<(u16, u16)> {
        std::fs::read_to_string(dir.join("equal.txt"))
            .unwrap()
            .lines()
            .map(|line| {
                let mut units = line
                    .split_whitespace()
                    .map(|hex| u16::from_str_radix(hex, 16).unwrap());
                (units.next().unwrap(), units.next().unwrap())
            })
            .collect()
    }

    /// Regenerates `uppercase.txt` from the output of
    /// `tools/ole32-names/probe.cs`.  Each group of characters ole32 calls
    /// equal is uppercased to one of its members, chosen so that the order
    /// of the groups matches the order of ole32's sibling tree; where more
    /// than one member would do, an uppercase letter is preferred.
    #[ignore = "needs the output of tools/ole32-names/probe.cs"]
    #[test]
    fn uppercase_generation() {
        use std::collections::BTreeMap;

        let dir = probe_dir();
        let mut groups: BTreeMap<u16, Vec<u16>> = BTreeMap::new();
        for (refused, kept) in probe_equal_pairs(&dir) {
            groups.entry(kept).or_insert_with(|| vec![kept]).push(refused);
        }
        let file = std::fs::File::open(dir.join("names.cfb")).unwrap();
        let comp = crate::CompoundFile::open(file).unwrap();
        let mut previous: Option<u16> = None;
        let mut table = Vec::new();
        for entry in comp.read_storage("/bmp").unwrap() {
            let units: Vec<u16> = entry.name().encode_utf16().collect();
            assert_eq!(units.len(), 1);
            let members = groups.remove(&units[0]).unwrap_or(vec![units[0]]);
            let fits: Vec<u16> = members
                .iter()
                .copied()
                .filter(|&unit| previous.map_or(true, |p| unit > p))
                .collect();
            let is_upper = |unit: u16| {
                char::from_u32(unit as u32).is_some_and(char::is_uppercase)
            };
            let upper = fits
                .iter()
                .copied()
                .find(|&unit| is_upper(unit))
                .or(fits.first().copied())
                .unwrap_or_else(|| {
                    panic!("no member of {:04X?} fits ole32's order", members)
                });
            for unit in members {
                if unit != upper {
                    table.push((unit, upper));
                }
            }
            previous = Some(upper);
        }
        assert!(groups.is_empty(), "groups missing from names.cfb");
        table.sort();
        let windows =
            std::fs::read_to_string(dir.join("windows.txt")).unwrap();
        let mut out = format!(
            "// Generated by `uppercase_generation` in path.rs from the \
             output of\n// tools/ole32-names/probe.cs, run on:\n// {}\n// \
             Do not edit.\n[\n",
            windows.trim()
        );
        let char = |unit: u16| char::from_u32(unit as u32).unwrap();
        for row in table.chunks(6) {
            let row: Vec<String> = row
                .iter()
                .map(|&(lower, upper)| {
                    format!("({:?}, {:?})", char(lower), char(upper))
                })
                .collect();
            out += &format!("    {},\n", row.join(", "));
        }
        out += "]\n";
        std::fs::write("src/internal/uppercase.txt", out).unwrap();
    }

    /// Checks the table against the output of `tools/ole32-names/probe.cs`:
    /// the file ole32 wrote passes Strict validation, which checks the order
    /// of its sibling trees, and ole32's equal names compare equal.
    #[ignore = "needs the output of tools/ole32-names/probe.cs"]
    #[test]
    fn uppercase_matches_ole32() {
        let dir = probe_dir();
        let file = std::fs::File::open(dir.join("names.cfb")).unwrap();
        let comp = crate::CompoundFile::open_strict(file).unwrap();
        let mixed: Vec<String> = comp
            .read_storage("/mixed")
            .unwrap()
            .map(|entry| entry.name().to_string())
            .collect();
        assert_eq!(mixed.len(), 7);
        for (refused, kept) in probe_equal_pairs(&dir) {
            let refused = String::from_utf16(&[refused]).unwrap();
            let kept = String::from_utf16(&[kept]).unwrap();
            assert_eq!(
                compare_names(&refused, &kept),
                Ordering::Equal,
                "{refused:?} vs {kept:?}"
            );
        }
    }
}

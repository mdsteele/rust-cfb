// Records how the Windows compound file implementation (ole32) compares
// storage and stream names, for regenerating src/internal/uppercase.txt.
//
// Build and run on Windows with the C# compiler that ships with .NET
// Framework:
//
//   C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /out:probe.exe probe.cs
//   probe.exe <output directory>
//
// It writes into the output directory:
//
//   names.cfb    A compound file written by ole32.  Storage "bmp" holds a
//                stream for every single-character name in the Basic
//                Multilingual Plane, created in code point order, so ole32
//                keeps the first character of each group it considers equal
//                and refuses the others.  Its sibling tree records the order
//                ole32 sorts names in.  Storage "mixed" holds two-unit names
//                that mix surrogate pairs with characters above them.
//   equal.txt    One line per refused character: its code unit, and the code
//                unit of the kept character ole32 considers equal to it, in
//                hex.  Each pair is confirmed in a storage of its own.
//   invalid.txt  Characters refused for another reason, with the HRESULT.
//   windows.txt  The Windows version the probe ran on.  The results don't
//                depend on the locale.
//
// The ignored test `uppercase_generation` in src/internal/path.rs turns
// these into the table.

using System;
using System.Collections.Generic;
using System.IO;
using System.Runtime.InteropServices;
using IStream = System.Runtime.InteropServices.ComTypes.IStream;

[ComImport, Guid("0000000b-0000-0000-C000-000000000046"),
 InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
interface IStorage {
    [PreserveSig] int CreateStream([MarshalAs(UnmanagedType.LPWStr)] string name,
        uint mode, uint reserved1, uint reserved2, out IStream stream);
    [PreserveSig] int OpenStream([MarshalAs(UnmanagedType.LPWStr)] string name,
        IntPtr reserved1, uint mode, uint reserved2, out IStream stream);
    [PreserveSig] int CreateStorage([MarshalAs(UnmanagedType.LPWStr)] string name,
        uint mode, uint reserved1, uint reserved2, out IStorage storage);
    [PreserveSig] int OpenStorage(IntPtr name, IntPtr priority, uint mode,
        IntPtr exclude, uint reserved, out IStorage storage);
    [PreserveSig] int CopyTo(uint count, IntPtr iids, IntPtr exclude, IStorage dest);
    [PreserveSig] int MoveElementTo(IntPtr name, IStorage dest, IntPtr newName, uint flags);
    [PreserveSig] int Commit(uint flags);
    [PreserveSig] int Revert();
    [PreserveSig] int EnumElements(uint r1, IntPtr r2, uint r3, out IntPtr e);
    [PreserveSig] int DestroyElement([MarshalAs(UnmanagedType.LPWStr)] string name);
}

static class Probe {
    [DllImport("ole32.dll", CharSet = CharSet.Unicode)]
    static extern int StgCreateStorageEx(string name, uint mode, uint format,
        uint attributes, IntPtr options, IntPtr reserved, ref Guid riid,
        out IStorage storage);
    [DllImport("ntdll.dll")]
    static extern ushort RtlUpcaseUnicodeChar(ushort c);

    const uint READWRITE = 0x2, SHARE_EXCLUSIVE = 0x10, CREATE = 0x1000,
        DELETEONRELEASE = 0x4000000;
    const int STG_E_FILEALREADYEXISTS = unchecked((int)0x80030050);

    static IStorage scratch;

    static int Main(string[] args) {
        string dir = args[0];
        Directory.CreateDirectory(dir);
        WriteVersion(Path.Combine(dir, "windows.txt"));

        IStorage root = Create(Path.Combine(dir, "names.cfb"), 0);
        scratch = Create(null, DELETEONRELEASE);
        IStorage bmp, mixed;
        Check(root.CreateStorage("bmp", READWRITE | SHARE_EXCLUSIVE, 0, 0, out bmp));
        Check(root.CreateStorage("mixed", READWRITE | SHARE_EXCLUSIVE, 0, 0, out mixed));

        var kept = new List<char>();
        var refused = new List<char>();
        using (var invalid = new StreamWriter(Path.Combine(dir, "invalid.txt"))) {
            for (int unit = 1; unit <= 0xFFFF; unit++) {
                if (unit >= 0xD800 && unit <= 0xDFFF) {
                    continue; // a lone surrogate is not a valid name
                }
                char c = (char)unit;
                int hr = TryCreate(bmp, c.ToString());
                if (hr == 0) {
                    kept.Add(c);
                } else if (hr == STG_E_FILEALREADYEXISTS) {
                    refused.Add(c);
                } else {
                    invalid.WriteLine(unit.ToString("X4") + " 0x" + hr.ToString("X8"));
                }
            }
        }

        // Find the kept character each refused one collided with.  Windows'
        // own uppercase function suggests candidates; anything it misses is
        // found by halving the list of kept characters.
        var byUpper = new Dictionary<ushort, List<char>>();
        foreach (char k in kept) {
            ushort u = RtlUpcaseUnicodeChar(k);
            if (!byUpper.ContainsKey(u)) byUpper[u] = new List<char>();
            byUpper[u].Add(k);
        }
        int searched = 0;
        using (var equal = new StreamWriter(Path.Combine(dir, "equal.txt"))) {
            foreach (char c in refused) {
                ushort u = RtlUpcaseUnicodeChar(c);
                var candidates = new List<char>();
                if (kept.BinarySearch((char)u) >= 0) candidates.Add((char)u);
                if (byUpper.ContainsKey(u)) candidates.AddRange(byUpper[u]);
                char partner = '\0';
                foreach (char k in candidates) {
                    if (Collides(new List<char> { k }, c)) { partner = k; break; }
                }
                if (partner == '\0') {
                    partner = Search(kept, c);
                    searched++;
                }
                equal.WriteLine(((int)c).ToString("X4") + " " + ((int)partner).ToString("X4"));
            }
        }

        foreach (string name in new[] {
            "\uE000\uE000", "\uFFFD\uFFFD", "\uD7FF\uD7FF",
            char.ConvertFromUtf32(0x10000), char.ConvertFromUtf32(0x1F600),
            char.ConvertFromUtf32(0x10428), char.ConvertFromUtf32(0x10400) }) {
            Check(TryCreate(mixed, name));
        }

        Marshal.ReleaseComObject(bmp);
        Marshal.ReleaseComObject(mixed);
        Marshal.ReleaseComObject(root);
        Marshal.ReleaseComObject(scratch);
        Console.WriteLine("kept " + kept.Count + " names, " + refused.Count +
            " equal to a kept one (" + searched + " found by search)");
        return 0;
    }

    /// Whether ole32 refuses `c` in a storage holding `names`.
    static bool Collides(List<char> names, char c) {
        IStorage storage;
        Check(scratch.CreateStorage("t", CREATE | READWRITE | SHARE_EXCLUSIVE, 0, 0, out storage));
        foreach (char k in names) Check(TryCreate(storage, k.ToString()));
        int hr = TryCreate(storage, c.ToString());
        Marshal.ReleaseComObject(storage);
        Check(scratch.DestroyElement("t"));
        return hr == STG_E_FILEALREADYEXISTS;
    }

    static char Search(List<char> kept, char c) {
        List<char> range = kept;
        while (range.Count > 1) {
            var half = range.GetRange(0, range.Count / 2);
            range = Collides(half, c) ? half : range.GetRange(half.Count, range.Count - half.Count);
        }
        if (!Collides(range, c)) {
            throw new Exception("no kept name equals U+" + ((int)c).ToString("X4"));
        }
        return range[0];
    }

    static int TryCreate(IStorage storage, string name) {
        IStream stream;
        int hr = storage.CreateStream(name, READWRITE | SHARE_EXCLUSIVE, 0, 0, out stream);
        if (hr == 0) Marshal.ReleaseComObject(stream);
        return hr;
    }

    static IStorage Create(string path, uint flags) {
        Guid iid = new Guid("0000000b-0000-0000-C000-000000000046");
        IStorage storage;
        Check(StgCreateStorageEx(path, CREATE | READWRITE | SHARE_EXCLUSIVE | flags,
            0, 0, IntPtr.Zero, IntPtr.Zero, ref iid, out storage));
        return storage;
    }

    static void Check(int hr) {
        if (hr != 0) throw new COMException("ole32 call failed", hr);
    }

    static void WriteVersion(string path) {
        var key = Microsoft.Win32.Registry.LocalMachine.OpenSubKey(
            @"SOFTWARE\Microsoft\Windows NT\CurrentVersion");
        File.WriteAllText(path,
            key.GetValue("ProductName") + " " + key.GetValue("DisplayVersion") +
            " build " + key.GetValue("CurrentBuild") + "." + key.GetValue("UBR") + "\r\n");
    }
}

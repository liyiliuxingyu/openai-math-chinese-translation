import tempfile
import unittest
from pathlib import Path

from tex_mirror import copy_sources


class SourceRetryTest(unittest.TestCase):
    def test_legacy_deb822_and_other_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            parts = root / "sources.list.d"
            parts.mkdir()
            out = root / "retry"
            out.mkdir()
            archive = b"https://archive.ubuntu.com/ubuntu"
            legacy = root / "sources.list"
            original = b"deb http://azure.archive.ubuntu.com/ubuntu/ noble main\n"
            legacy.write_bytes(original)
            mirrors = parts / "ubuntu.sources"
            lines = (b"Types: deb\nURIs: mirror+file:/etc/apt/apt-mirrors.txt\n"
                     b"Suites: noble noble-updates\nComponents: main\n"
                     b"Signed-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg\n")
            mirrors.write_bytes(lines)
            extra = parts / "extra.list"
            extra.write_bytes(b"deb mirror+file:///etc/apt/apt-mirrors.txt noble main\n")
            other = parts / "other.sources"
            unchanged = (b"URIs: https://security.ubuntu.com/ubuntu\n"
                         b"URIs: mirror+file:/etc/apt/apt-mirrors.txt.bak\n"
                         b"URIs: https://azure.archive.ubuntu.com/ubuntu-other\n")
            other.write_bytes(unchanged)
            (parts / "old.list.save").write_bytes(original)
            self.assertEqual(copy_sources(root, out), 3)
            self.assertEqual(legacy.read_bytes(), original)
            self.assertEqual(mirrors.read_bytes(), lines)
            self.assertEqual((out / legacy.name).read_bytes(), b"deb " + archive + b" noble main\n")
            dest = out / parts.name
            self.assertEqual((dest / mirrors.name).read_bytes(),
                             lines.replace(b"mirror+file:/etc/apt/apt-mirrors.txt", archive))
            self.assertEqual((dest / extra.name).read_bytes(), (out / legacy.name).read_bytes())
            self.assertEqual((dest / other.name).read_bytes(), unchanged)
            self.assertFalse((dest / "old.list.save").exists())

    def test_no_legacy_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            parts = root / "sources.list.d"
            parts.mkdir()
            (parts / "ubuntu.sources").write_bytes(b"URIs: https://azure.archive.ubuntu.com/ubuntu")
            out = root / "retry"
            out.mkdir()
            self.assertEqual(copy_sources(root, out), 1)
            self.assertEqual((out / "sources.list").read_bytes(), b"")
            self.assertEqual((out / parts.name / "ubuntu.sources").read_bytes(),
                             b"URIs: https://archive.ubuntu.com/ubuntu")


if __name__ == "__main__":
    unittest.main()


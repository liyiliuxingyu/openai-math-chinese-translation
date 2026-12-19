"""Regression tests for complete resume archives and legacy PGF repair."""
import hashlib
from pathlib import Path
import tempfile
import unittest
import zipfile

from resumepack import MANIFEST, PGF, included, inspect, repair


class ResumeChecks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.root / "sample.zip"
        self.commit = "a" * 40

    def sample(self, expected, actual):
        lines = [f"{hashlib.sha256(v).hexdigest()}  {k.removeprefix('paper_updates/')}\n"
                 for k, v in expected.items()]
        with zipfile.ZipFile(self.path, "w") as z:
            z.writestr("SOURCE_COMMIT.txt", self.commit + "\n")
            z.writestr(MANIFEST, "".join(lines))
            for k, v in actual.items():
                z.writestr(k, v)

    def test_output_filter(self):
        self.assertTrue(included(PGF + "unit.tex"))
        self.assertTrue(included("paper_updates/original/1000/runtime/source.tex"))
        for item in ("runtime/release/report", "paper_updates/runtime/book.pdf", "a/.lake/b"):
            self.assertFalse(included(item))

    def test_inventory_contents_commit(self):
        name = PGF + "unit.tex"
        correct = {name: b"abc"}
        self.sample(correct, correct)
        inspect(self.path, self.commit, [MANIFEST, name])
        with self.assertRaises(ValueError):
            inspect(self.path, "b" * 40)
        with self.assertRaises(ValueError):
            inspect(self.path, self.commit, [MANIFEST, name, "tools/check.py"])
        for actual in ({}, {name: b"ab"}, {**correct, name + ".old": b"abc"}):
            self.sample(correct, actual)
            with self.assertRaises(ValueError):
                inspect(self.path)

    def test_legacy_pgfs_only(self):
        entries = {f"{PGF}basiclayer/pgf{j}.tex": str(j).encode() for j in range(55)}
        for filename, data in entries.items():
            f = self.root / filename
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(data)
        self.sample(entries, {})
        old = self.path.read_bytes()
        new = self.root / "fixed.zip"
        with self.assertRaises(ValueError):
            inspect(self.path)
        repair(self.path, new, self.root)
        self.assertEqual(old, self.path.read_bytes())
        inspect(new, self.commit, [MANIFEST, *entries])
        with self.assertRaises(FileExistsError):
            repair(self.path, new, self.root)
        f.write_bytes(b"bad")
        with self.assertRaises(ValueError):
            repair(self.path, self.root / "wrong.zip", self.root)
        self.assertFalse((self.root / "wrong.zip").exists())
        self.sample({**entries, "paper_updates/unrelated.tex": b"abc"}, {})
        with self.assertRaises(ValueError):
            repair(self.path, self.root / "other.zip", self.root)


if __name__ == "__main__":
    unittest.main()


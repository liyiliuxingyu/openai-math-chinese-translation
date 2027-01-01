"""Simulate catalogue changes without using network access or credentials."""
import base64
from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import upstream as monitor


OLD = "preprints/a/old.pdf"
VP = "preprints/b/legacy.pdf"
A = "preprints/c/current.pdf"
B = "preprints/d/current.pdf"
TITLES = {OLD: {"title": "Reference", "note": ""}}
INDEX = {OLD: {"id": "1", "title": "Reference"}, VP: {"id": "VP", "title": "VP"}}
BLOBS = {OLD: "a" * 40, VP: "b" * 40}


def rows(entries, blobs):
    report = monitor.compare(INDEX, (TITLES, BLOBS), (entries, blobs))
    return {x["path"]: x for x in report["inventory"]}


class Monitor(unittest.TestCase):
    def test_collection_siblings_and_shared_guide(self):
        base = "preprints/series/"
        a, b = [base + name + "/paper.pdf" for name in ("XXIV", "XXV")]
        titles = {a: {"title": "First"}, b: {"title": "Second"}}
        index = {name: dict(row, id=str(i)) for i, (name, row)
                 in enumerate(titles.items(), 1)}
        before = {a: "1"*40, b: "2"*40, base + "XXIV/src/main.tex": "3"*40}
        shared = base + "guide/guide.pdf"
        after = {a: before[a], b: before[b], shared: "4"*40}
        diff = monitor.compare(index, (titles, before), (titles, after))
        self.assertEqual(diff["review"], [
            {"path": a, "changes": ["source_or_companion_changed"]}])
        self.assertEqual([r["path"] for r in diff["other_changed_blobs"]],
                         [base + "XXIV/src/main.tex", shared])
        guide_only = monitor.compare(index, (titles, before),
                                     (titles, {**before, shared: "4"*40}))
        self.assertFalse(guide_only["review"])
        self.assertEqual(guide_only["other_changed_blobs"][0]["path"], shared)

    def test_legacy_still_present(self):
        self.assertEqual(rows(TITLES, BLOBS)[VP]["changes"], [])
        self.assertEqual(rows(TITLES, {OLD: "a"*40})[VP]["changes"], ["legacy_removed"])

    def test_same_title_in_update(self):
        entries = {**TITLES, A: {"title": "Z &amp; Y"}, B: {"title": "<i>z</i> & y"}}
        result = rows(entries, {**BLOBS, A: "c"*40, B: "d"*40})
        for x, y in ((A, B), (B, A)):
            self.assertEqual(result[x]["changes"], ["same_title_new_version"])
            self.assertEqual(result[x]["same_title"], [y])

    def test_same_bytes_in_update(self):
        entries = {**TITLES, A: {"title": "I"}, B: {"title": "II"}}
        result = rows(entries, {**BLOBS, A: "e"*40, B: "e"*40})
        for x, y in ((A, B), (B, A)):
            self.assertEqual(result[x]["same_blob"], [y])
            self.assertEqual(result[x]["changes"], ["same_blob_in_snapshot"])

    def test_legacy_blob_under_new_path(self):
        current = {**TITLES, A: {"title": "Alternate"}}
        r = rows(current, {**BLOBS, A: BLOBS[VP]})
        self.assertEqual(r[A]["changes"], ["same_blob_new_path"])
        self.assertEqual(r[A]["same_blob"], [VP])

    def test_companion_only_and_version(self):
        r = rows(TITLES, {**BLOBS, "preprints/a/appendix.tex": "c"*40})
        self.assertEqual(r[OLD]["changes"], ["source_or_companion_changed"])
        r = rows({OLD: {"title": "Updated", "note": ""}}, {**BLOBS, OLD: "e"*40})
        self.assertEqual(r[OLD]["changes"], ["title_or_note_changed", "revised_pdf"])
        self.assertEqual(rows({}, BLOBS)[OLD]["changes"], ["unlisted"])
        self.assertEqual(rows({}, {VP: BLOBS[VP]})[OLD]["changes"], ["removed"])

    def test_tree_truncation_is_an_error(self):
        with patch.object(monitor, "api", return_value={"truncated": True, "tree": []}):
            with self.assertRaises(ValueError):
                monitor.tree("0"*40, True)

    def test_root_changes_without_manuscript_changes(self):
        data = b"**1 manuscripts covering 1 result**\n&emsp;[Reference](preprints/a/old.pdf)\n"
        key = hashlib.sha1(b"blob %d\0" % len(data)+data).hexdigest()
        def api(path):
            if path == "ref/heads/main":
                return {"object": {"sha": "1"*40}}
            if path.startswith("commits/"):
                return {"tree": {"sha": path.split("/")[1]}}
            self.assertEqual(path, "blobs/"+key)
            return {"encoding": "base64", "content": base64.b64encode(data).decode()}

        def tree(sha, recursive=False):
            if recursive:
                self.assertEqual(sha, "2"*40)
                return {p.split("/", 1)[1]: ("blob", obj) for p, obj in BLOBS.items()}
            return {"lean": ("tree", sha), "overview.pdf": ("blob", sha),
                    "CONTENTS.md": ("blob", key), "preprints": ("tree", "2"*40)}

        with TemporaryDirectory() as dest:
            out = Path(dest)/"result.json"
            with patch.multiple(monitor, REPORT=out, tree=tree, api=api, catalogue=lambda: ("0"*40, INDEX)), \
                    patch.dict("os.environ", {"GITHUB_STEP_SUMMARY": ""}):
                with redirect_stdout(StringIO()):
                    self.assertEqual(monitor.main(), 0)
            result = json.loads(out.read_bytes())
            self.assertEqual(set(result["root_changes"]), {"overview.pdf", "lean"})
            self.assertEqual(result["review"], [])
            self.assertEqual(result["other_changed_blobs"], [])


if __name__ == "__main__":
    unittest.main()


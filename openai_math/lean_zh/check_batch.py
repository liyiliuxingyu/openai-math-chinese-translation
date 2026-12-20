"""核对中文副本、批次原件与各次上游换版保留的原件。无须联网。"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from lean_comments import mask
from verify import BASE, MANIFEST, PIN, compare, digest, require, strip_notice


def read(path):
    return json.loads(path.read_bytes())


PREVIOUS = "d8a83e95f2784780115951f4e26343f0de305676"
FIRST = "0a7d702ba75db81ba09de7600adeefcd637588c1"
EDITION = read(BASE / "upstream-2026-12-20.json")
REVISED = {e["path"]: e for e in EDITION["revised"]}


def verify_pair(item, folder=BASE):
    name = item["path"]
    require(name.endswith(".lean") and ".." not in Path(name).parts, name)
    source = folder / "original" / name
    target = folder / "lean" / name
    require((folder / "original").resolve() in source.resolve().parents, name)
    require((folder / "lean").resolve() in target.resolve().parents, name)
    en, zh = source.read_bytes(), target.read_bytes()
    oid = hashlib.sha1(b"blob %d\0" % len(en) + en).hexdigest()
    require(oid == item["blob"] and digest(en) == item["original_sha256"], name)
    require(digest(zh) == item["translated_sha256"], name)
    translated = strip_notice(zh.decode(), bool(item["translated"]))
    require(compare(en.decode(), translated, name) == item["translated"], name)
    require(len(en.decode().splitlines()) == len(translated.splitlines()) == item["lines"], name)
    if "masked_sha256" in item:
        require(digest(mask(en.decode()).encode()) == item["masked_sha256"], name)
    if folder == BASE:
        row = MANIFEST["files"][name]
        require(row["blob"] == oid and row["sha256"] == digest(zh), name)
        require(row["counts"].get("translated", 0) == item["translated"], name)
        require(row["lines"] == item["lines"], name)


def verify_batch(record: Path) -> int:
    batch = read(record)
    number = batch["batch"]
    require(number >= 11 and record.stem == f"{number:04d}", "批次编号不符")
    expected = FIRST if number <= 31 else PREVIOUS if number <= 67 else PIN
    require(batch["commit"] == expected and MANIFEST["commit"] == PIN, "底本变化")
    results = set()
    for item in batch["files"]:
        name = item["path"]
        require(name not in results, name)
        results.add(name)
        if name in REVISED and number <= 67:
            require(item["blob"] == REVISED[name]["old_blob"], name)
            verify_pair(item, BASE / "editions" / PREVIOUS[:12])
        else:
            verify_pair(item)
    require(bool(results), "空批次")
    return len(results)


def verify_editions():
    """同一路径换版后，两代原文与相应译注分别校验，进度只计当前路径一次。"""
    require(EDITION["from_commit"] == PREVIOUS and EDITION["to_commit"] == PIN, "修订底本不符")
    require(len(REVISED) == len(EDITION["revised"]) == 3, "修订数不符")
    prior = BASE / "editions" / PREVIOUS[:12]
    for name, rec in REVISED.items():
        require(rec["archive"] == prior.relative_to(BASE).as_posix(), name)
        require(rec["old_blob"] != rec["new_blob"] == rec["current"]["blob"], name)
        require(rec["current"]["path"] == name, name)
        verify_pair(rec["current"])
        verify_pair({
            "path": name, "blob": rec["old_blob"],
            "original_sha256": rec["old_original_sha256"],
            "translated_sha256": rec["old_translation_sha256"],
            "translated": rec["old_translated"], "lines": rec["old_lines"],
        }, prior)


if __name__ == "__main__":
    total = sum(verify_batch(p) for p in sorted((BASE / "batches").glob("*.json")))
    require(total > 0, "找不到批次")
    verify_editions()
    print(f"已与 {total} 份批次原件逐项比对。另核对 {len(REVISED)} 个修订路径的新旧两版，不包含 Lean 编译。")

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
DEC19 = "25d68c071b4859f800ddbe07a3d51f37830104d2"
EDITIONS = [
    (PREVIOUS, DEC19, read(BASE / "upstream-2026-12-20.json")),
    (DEC19, PIN, read(BASE / "upstream-2026-12-27.json")),
]
# 用路径和对象号一起查找。一个路径可能经过不止一次修订。
ARCHIVES = {
    (item["path"], item["old_blob"]): BASE / "editions" / prev[:12]
    for prev, _, edition in EDITIONS for item in edition["revised"]
}


def location(item):
    return ARCHIVES.get((item["path"], item["blob"]), BASE)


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
    expected = (FIRST if number <= 31 else PREVIOUS if number <= 67
                else DEC19 if number <= 178 else PIN)
    require(batch["commit"] == expected and MANIFEST["commit"] == PIN, "底本变化")
    results = set()
    for item in batch["files"]:
        name = item["path"]
        require(name not in results, name)
        results.add(name)
        verify_pair(item, location(item))
    require(bool(results), "空批次")
    return len(results)


def verify_editions():
    """同一路径换版后，两代原文与相应译注分别校验，进度只计当前路径一次。"""
    require(len(ARCHIVES) == sum(len(e["revised"]) for _, _, e in EDITIONS) == 6,
            "修订记录数不符")
    for prev, new, edition in EDITIONS:
        require(edition["from_commit"] == prev and edition["to_commit"] == new, "修订底本不符")
        prior = BASE / "editions" / prev[:12]
        names = set()
        for rec in edition["revised"]:
            name = rec["path"]
            require(name not in names and rec["archive"] == prior.relative_to(BASE).as_posix(), name)
            names.add(name)
            cur = rec["current"]
            require(rec["old_blob"] != rec["new_blob"] == cur["blob"], name)
            require(cur["path"] == name, name)
            verify_pair(cur, location(cur))
            verify_pair({
                "path": name, "blob": rec["old_blob"],
                "original_sha256": rec["old_original_sha256"],
                "translated_sha256": rec["old_translation_sha256"],
                "translated": rec["old_translated"], "lines": rec["old_lines"],
            }, prior)
    latest = EDITIONS[-1][2]
    require(latest["new_count"] == latest["previous_count"] + latest["added"] - latest["removed"],
            "路径数不符")
    require(len(latest["revised"]) + len(latest["pending_revisions"]) == latest["changed"], "修订数")
    entries = latest["added_entries"]
    require(len({i["path"] for i in entries}) == len(entries) == 22, "新增入口不完整")
    algebra = latest["added_algebra"]
    require(len({item["path"] for item in algebra}) == len(algebra) == 5, "代数模块不完整")
    require(all(x["path"].startswith("OAI/Algebra/") for x in algebra), "代数模块目录异常")
    for entry in entries + algebra:
        verify_pair(entry, location(entry))
    for rec in latest["associated_files"]:
        name = rec["path"]
        require(name == "formalization.yaml" or
                (name.startswith("ComparatorChallenges/") and name.endswith(".json")), name)
        target = BASE / "lean" / name
        require((BASE / "lean").resolve() in target.resolve().parents, name)
        raw = target.read_bytes()
        require(digest(raw) == rec["sha256"] == MANIFEST["files"][name]["sha256"], name)
        require(hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() ==
                rec["new_blob"] == MANIFEST["files"][name]["blob"], name)
        if rec["old_blob"]:
            prior = (BASE / "editions" / DEC19[:12] / "lean" / name).read_bytes()
            require(hashlib.sha1(b"blob %d\0" % len(prior) + prior).hexdigest() == rec["old_blob"], name)


def verify_local_december():
    """只检查本地编译记录与各份源码的对应关系。"""
    record = read(BASE / "local-2026-12-27.json")
    edition = EDITIONS[-1][2]
    require(record["source"] == edition["to_commit"], "编译底本")
    require(record["toolchain"] == (BASE / "lean/lean-toolchain").read_text().strip(), "工具链")
    locked, = [d["rev"] for d in read(BASE / "lean/lake-manifest.json")["packages"]
               if d["name"] == "mathlib"]
    require(record["mathlib"] == locked, "编译记录的 mathlib 提交")
    actual = record["modules"]
    expected = {r["path"]: r["translated_sha256"] for r in edition["added_algebra"] + [
        v for v in edition["added_entries"] if v["path"].startswith("ComparatorChallenges/")]}
    require(len(actual) == len(expected) == 16 and not record["comparator_run"]
            and not record["full_project_built"], "本地检查范围")
    require({r["path"]: r["sha256"] for r in actual} == expected, "本地编译文件")
    for r in actual:
        challenge = r["path"].startswith("ComparatorChallenges/")
        require(r["exit_code"] == 0 and r["sorry_warnings"] == int(challenge), r["path"])


def verify_local_0193():
    """核对本地编译记录，未完成部分必须逐一列出。二进制产物不入库。"""
    import re
    batch = read(BASE / "batches" / "0193.json")
    rec = read(BASE / "local-0193.json")
    names = {item["path"]: item for item in batch["files"]}
    require(rec["source"] == batch["commit"] and rec["batch"] == batch["batch"] == 193,
            "0193 编译底本或批号")
    require(rec["toolchain"] == batch["toolchain"] and rec["mathlib"] == batch["mathlib"]
            and "4.34.1," in rec["lean"]
            and "5045d0056413266e57c625dcd7c365b10e377c52" in rec["lean"], "0193 编译版本")
    require(not rec["full_project_built"] and not rec["comparator_run"], "0193 本地编译范围")
    done = {row["path"] for row in rec["modules"]}
    require(len(names) == rec["total"] == 80 and done <= names.keys()
            and len(done) == len(rec["modules"]) == rec["success"]
            and rec["pending"] == sorted(names.keys() - done)
            and len(rec["pending"]) == rec["unverified"], "0193 目标清单")
    for row in rec["modules"]:
        path = row["path"]
        require(row["target"] and row["translated"] and row["code"] == 0
                and row["sha256"] == names[path]["translated_sha256"]
                and row["source"] == names[path]["blob"], path)
        require(row["start"] <= row["end"] <= rec["through_utc"]
                and 0 <= row["sorry"] <= row["warnings"]
                and all(re.fullmatch("[a-f0-9]{64}", row[k]) for k in ("olean", "log_sha256")), path)


if __name__ == "__main__":
    total = sum(verify_batch(p) for p in sorted((BASE / "batches").glob("*.json")))
    require(total > 0, "找不到批次")
    verify_editions()
    verify_local_december()
    verify_local_0193()
    print(f"已与 {total} 份批次原件逐项比对。另核对 {len(ARCHIVES)} 次换版的原件与译注、"
          "12 月 25 日新增的 22 个入口及声明文件、5 个代数模块，不包含 Lean 编译。")

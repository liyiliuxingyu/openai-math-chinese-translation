"""按固定版本提取或写入一批 Lean 注释。只编辑 zh，纯公式、纯符号或纯代码可只填 reason。"""
import argparse
from collections import Counter
import hashlib
from itertools import chain, islice
import json
from pathlib import Path
import re
import subprocess

from inventory import inventory
from lean_comments import mask, scan
from verify import BASE, MANIFEST, NOTICE, PIN, SOURCE, compare, digest, require, strip_notice

CATALOG = BASE / "manifest.json"
HEADER = re.compile(r"(?i)^\s*(?:Copyright\b|Authors?\s*:|SPDX-License-Identifier:|"
                    r"Licensed under\b|Released under\b|All rights reserved\b|Apache License\b)")


def original(repo, name):
    """只从固定提交读取，不使用上游工作区文件。"""
    git = ["git", "--no-replace-objects", "-C", str(repo)]
    oid = subprocess.check_output(git + ["rev-parse", "--verify", f"{PIN}:lean/{name}"]).strip()
    raw = subprocess.check_output(git + ["cat-file", "blob", oid.decode("ascii")])
    actual = hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest()
    require(actual == oid.decode("ascii"), f"原件校验失败 {name}")
    return actual, raw.decode("utf-8")


def extract(repo, prefix, limit):
    require(type(limit) is int and limit > 0 and isinstance(prefix, str), "前缀或数量有误")
    require(MANIFEST["commit"] == PIN, "清单版本不符")
    todo = (p for p, _, n in inventory(repo) if n is None and p.startswith(prefix))
    files, sources = [], {}
    for path in islice(todo, limit):
        blob, src = original(repo, path)
        sources[path] = src
        comments = []
        line, last = 1, 0
        for a, b, _ in scan(src):
            line += src.count("\n", last, a)
            last = a
            en = src[a:b].strip()
            keep = ""
            if not en:
                keep = "empty"
            elif HEADER.search(en) and "adapted from Mathlib." not in en:
                keep = "license"
            elif en == "shake: keep":
                keep = "directive"
            comments.append(dict(path=path, line=line, en=en, keep=keep, zh="", reason=""))
        files.append(dict(path=path, blob=blob, comments=comments))
    require(files, "该前缀下没有待处理文件")
    return dict(commit=PIN, prefix=prefix, limit=limit, files=files), sources


def mark(text, path):
    """只用原有空行或行注释。再扫描一次，避免把标记插进字符串或块注释。"""
    blanks = re.finditer(r"^$", text, re.M)
    comments = re.finditer(r"(?<=\n)--", text)
    for m in chain(blanks, comments):
        i = m.start()
        if i == len(text):
            continue
        marked = text[:i] + NOTICE + (" " if m[0] else "") + text[i:]
        if any(a == i + 2 and kind == "--" for a, _, kind in scan(marked)):
            require(strip_notice(marked, True) == text, f"无法还原标记 {path}")
            return marked
    raise ValueError(f"没有可放译本标记的空行或独立行注释 {path}")


def render(item, src):
    path = item["path"]
    counts, parts, last = Counter(), [], 0
    for (a, b, _), row in zip(scan(src), item["comments"], strict=True):
        en, zh, reason = row["en"], row["zh"], row["reason"]
        where = f"{path} 第 {row['line']} 行"
        require(isinstance(zh, str) and isinstance(reason, str), where)
        kind, value = row["keep"], src[a:b]
        if kind:
            require(not zh and not reason, f"保留项不可改写 {where}")
        elif reason:
            require(not zh and reason in {"纯公式", "纯符号", "纯代码"}, f"保留理由不符 {where}")
            plain = re.sub(r"\x60[^\x60]+\x60|\$[^$]*\$|https?://\S+", "", en)
            require(not re.search(r"[a-zA-Z]{2,}\s+[a-zA-Z]{2,}", plain), f"疑似未译正文 {where}")
            kind = "notation"
        else:
            require(zh.strip() and zh != en and zh.strip() == zh, f"漏译或首尾多余空白 {where}")
            require("/-" not in zh and "-/" not in zh, f"译文含块注释分隔符 {where}")
            require([bool(x.strip()) for x in en.split("\n")] ==
                    [bool(x.strip()) for x in zh.split("\n")], f"空行变化 {where}")
            value = value.replace(en, zh, 1)
            kind = "translated"
        counts[kind] += 1
        parts.extend((src[last:a], value))
        last = b
    text = "".join(parts) + src[last:]
    require(compare(src, text, path) == counts["translated"], f"译文计数不符 {path}")
    output = mark(text, path) if counts["translated"] else text
    require(strip_notice(output, text != src) == text, path)
    require(len(output.splitlines()) == len(src.splitlines()), f"行数变化 {path}")
    raw = output.encode()
    entry = dict(blob=item["blob"], lines=len(src.splitlines()), counts=dict(counts),
                 masked_sha256=digest(mask(src).encode()), sha256=digest(raw))
    return raw, entry


def dump(data, stream):
    json.dump(data, stream, indent=2, ensure_ascii=False)
    stream.write("\n")


def apply(repo, data):
    require(data["commit"] == PIN, "输入批次的底本版本不符")
    for item in data["files"]:
        require(item["path"] not in MANIFEST["files"], f"已收录 {item['path']}")
    expected, sources = extract(repo, data["prefix"], data["limit"])
    require(len(data["files"]) == len(expected["files"]), "待处理文件数不符")
    for item, ref in zip(data["files"], expected["files"], strict=True):
        require(len(item["comments"]) == len(ref["comments"]), f"注释数不符 {ref['path']}")
        for row, template in zip(item["comments"], ref["comments"], strict=True):
            template.update(zh=row["zh"], reason=row["reason"])
    require(data == expected, "预期批次与输入不符。请核对版本、路径、原文和待处理状态")
    files, outputs = MANIFEST["files"].copy(), {}
    for item in expected["files"]:
        name = item["path"]
        target = SOURCE / name
        require(name not in files and not target.exists(), f"文件已存在 {name}")
        require(target.resolve() == target and target.is_relative_to(SOURCE), f"路径异常 {name}")
        outputs[target], files[name] = render(item, sources[name])
    summary = Counter(lean=0, changed=0, translated=0)
    for name, entry in files.items():
        if name.endswith(".lean"):
            summary.update(entry["counts"])
            summary["changed"] += int(entry["counts"].get("translated", 0) > 0)
            summary["lean"] += 1
    report = dict(MANIFEST, files=dict(sorted(files.items())), summary=dict(summary))

    # 独占临时清单，所有检查通过后才创建新文件。写入失败时只清理本次新建的文件。
    pending = CATALOG.with_suffix(".json.tmp")
    created = []
    stream = pending.open("x", encoding="utf-8", newline="\n")
    try:
        with stream:
            require(json.loads(CATALOG.read_text(encoding="utf-8")) == MANIFEST, "清单已更新")
            dump(report, stream)
        for path, raw in outputs.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as f:
                created.append(path)
                f.write(raw)
        pending.replace(CATALOG)
    except BaseException:
        for path in created:
            path.unlink(missing_ok=True)
        pending.unlink(missing_ok=True)
        raise
    print(f"新增 {len(outputs)} 个文件。累计翻译 {summary['translated']} 处注释。")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="action", required=True)
    out = cmd.add_parser("extract", help="提取待处理文件。已有输出文件不会被覆盖")
    inp = cmd.add_parser("apply", help="逐项检查后写入副本及清单，不提交到 Git")
    for sub in (out, inp):
        sub.add_argument("--upstream", type=Path, required=True, help="包含固定提交的上游仓库")
    out.add_argument("--limit", type=int, default=10)
    out.add_argument("--prefix", default="")
    out.add_argument("--output", type=Path, required=True)
    inp.add_argument("--input", type=Path, required=True)
    args = parser.parse_args()
    if args.action == "extract":
        data, _ = extract(args.upstream, args.prefix, args.limit)
        with args.output.open("x", encoding="utf-8") as f:
            dump(data, f)
        print(f"已提取 {len(data['files'])} 个文件。保留 keep 非空的条目，其余填写 zh 或 reason。")
    else:
        apply(args.upstream, json.loads(args.input.read_text(encoding="utf-8")))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, TypeError, KeyError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"未完成。{exc}") from exc

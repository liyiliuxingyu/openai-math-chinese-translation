"""核对中文注释副本。全程只读，不构建或执行 Lean 项目。"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from lean_comments import mask, scan

BASE = Path(__file__).resolve().parent
SOURCE = BASE / "lean"
MANIFEST = json.loads((BASE / "manifest.json").read_text(encoding="utf-8"))
PIN = "d8a83e95f2784780115951f4e26343f0de305676"
NOTICE = "-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。"


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def original_blobs(repo):
    """从锁定提交读取原始 blob，也支持裸仓库。"""
    files = MANIFEST["files"]
    tree = subprocess.check_output(
        ["git", "-C", str(repo), "ls-tree", "-rz", PIN, "--", "lean/"]
    )
    actual = {}
    for item in tree.rstrip(b"\x00").split(b"\x00"):
        info, path = item.split(b"\t", 1)
        name = path.decode("utf-8").removeprefix("lean/")
        if name in files:
            actual[name] = info.split()[2].decode("ascii")
    for name, entry in files.items():
        require(actual.get(name) == entry["blob"], f"原文件版本不符 {name}")
    with subprocess.Popen(
        ["git", "-C", str(repo), "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as proc:
        for name, info in files.items():
            proc.stdin.write((info["blob"] + "\n").encode("ascii"))
            proc.stdin.flush()
            header = proc.stdout.readline().split()
            require(len(header) == 3, f"缺少上游对象 {name}")
            blob, kind, length = header
            require(kind == b"blob" and blob.decode() == info["blob"], name)
            raw = proc.stdout.read(int(length))
            require(len(raw) == int(length) and proc.stdout.read(1) == b"\n", name)
            require(hashlib.sha1(b"blob " + length + b"\0" + raw).hexdigest() == info["blob"], name)
            yield name, raw
        proc.stdin.close()
        require(proc.wait() == 0, "读取 Git 对象失败")


def strip_notice(text, changed):
    # Unmodified modules retain the notice of the source edition that
    # introduced them. original_blobs still checks every object at PIN.
    legacy = NOTICE.replace("@d8a83e9", "@0a7d702")
    text = text.replace(legacy, NOTICE)
    require(text.count(NOTICE) == int(changed), "译注标记不一致")
    if not changed:
        return text
    if text.startswith(NOTICE + "\n"):
        return text.removeprefix(NOTICE)
    if "\n" + NOTICE + " --" in text:
        return text.replace("\n" + NOTICE + " --", "\n--", 1)
    require("\n" + NOTICE + "\n" in text, "译注标记必须独占原来的空行")
    return text.replace("\n" + NOTICE + "\n", "\n\n", 1)


def compare(original, translated, name):
    """检查非注释字符、行号、注释边界、公式、代码片段、许可与链接。"""
    require(mask(original) == mask(translated), f"可执行内容变化 {name}")
    before, after = list(scan(original)), list(scan(translated))
    require(len(before) == len(after), f"注释数量变化 {name}")
    count = 0
    for (a, b, kind), (x, y, newkind) in zip(before, after):
        en, zh = original[a:b], translated[x:y]
        require(kind == newkind, f"注释类别变化 {name}")
        require(en.count("\n") == zh.count("\n"), f"行数变化 {name}")
        if "Copyright " in en and "Apache License" in en:
            require(en == zh, f"许可头变化 {name}")
        if en.strip().startswith("Copyright ") and "license" in en.lower():
            if "adapted from" in en and "Apache License" not in en:
                require(en.strip().split("\n\n")[0] == zh.strip().split("\n\n")[0], name)
                require("This code has been modified." in zh, name)
            else:
                require(en == zh, f"版权或署名变化 {name}")
        if en == zh:
            continue
        count += 1
        require(re.search(r"[\u4e00-\u9fff]", zh), f"译文待核 {name}")
        for pat in (r"\x60[^\x60]+\x60", r"\$[^$]*\$", r"https?://[^\s)>]+"):
            require(sorted(re.findall(pat, en)) == sorted(re.findall(pat, zh)),
                    f"行内代码、公式或链接变化 {name}")
    return count


def verify(repo=None, directory=SOURCE):
    files = MANIFEST["files"]
    require(MANIFEST["commit"] == PIN, "底本哈希不一致")
    upstream = original_blobs(repo) if repo else None
    stats = {"lean": 0, "translated": 0, "changed": 0}
    for name, entry in files.items():
        if repo:
            original_name, original = next(upstream)
            require(name == original_name, name)
        path = Path(name)
        require(not path.is_absolute() and ".." not in path.parts, name)
        raw = (directory / path).read_bytes()
        require(digest(raw) == entry["sha256"], f"本地文件校验失败 {name}")
        if path.suffix != ".lean":
            if repo:
                require(original == raw, f"非 Lean 文件发生变化 {name}")
            continue
        stats["lean"] += 1
        num = entry["counts"].get("translated", 0)
        stats["changed"] += int(num > 0)
        stats["translated"] += num
        text = strip_notice(raw.decode("utf-8"), num > 0)
        require(len(text.splitlines()) == entry["lines"], f"行数不符 {name}")
        require(digest(mask(text).encode()) == entry["masked_sha256"], f"代码不符 {name}")
        if repo:
            actual = compare(original.decode("utf-8"), text, name)
            require(actual == num, f"翻译计数不符 {name}")
    if repo:
        require(next(upstream, None) is None, "上游对象数目异常")
    for key, value in stats.items():
        require(MANIFEST["summary"][key] == value, f"合计不符 {key}")
    mode = "已与原始 Git 对象逐项比对" if repo else "已核对本地文件与清单"
    print(f"{mode}。{stats['lean']} 个 Lean 文件，{stats['changed']} 个含译文，"
          f"{stats['translated']} 处注释已译。")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="包含指定提交的 openai/math 仓库路径")
    verify(parser.parse_args().upstream)

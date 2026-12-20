"""读取全库路径清单，列出待处理项或导出逐文件进度。"""
import argparse
from collections import Counter
import csv
import gzip
from pathlib import Path
import subprocess

from verify import BASE, MANIFEST, PIN, digest, require

PATHS_SHA256 = "a9b4887744ae411fcfe12faa7f4e743ad6de91b8f36c8c8424563f26819b9324"


def inventory(repo=None):
    raw = gzip.decompress((BASE / "paths.txt.gz").read_bytes())
    require(digest(raw) == PATHS_SHA256, "全库清单校验失败")
    paths = raw.decode("utf-8").splitlines()
    require(len(paths) == len(set(paths)) == 235903, "路径数或唯一性错误")
    if repo:
        tree = subprocess.check_output(
            ["git", "-C", str(repo), "ls-tree", "-rz", "--name-only", PIN]
        )
        names = sorted(p.decode("utf-8") for p in tree.split(b"\0") if p.endswith(b".lean"))
        require(names == ["lean/" + p for p in paths], "上游路径与清单不一致")
    files = MANIFEST["files"]
    published = {p for p in files if p.endswith(".lean")}
    require(published <= set(paths), "副本存在清单以外的路径")
    present = {p.relative_to(BASE / "lean").as_posix() for p in (BASE / "lean").rglob("*.lean")}
    require(present == published, "磁盘上的副本与 manifest.json 不一致")
    for p in paths:
        info = files.get(p)
        if info is None:
            yield p, "待处理", None
            continue
        counts = info["counts"]
        n = counts.get("translated", 0)
        state = "已译" if n else ("仅含保留内容" if counts else "无注释")
        yield p, state, n


def by_directory(rows):
    """将所有路径按一级学科归类，未查文件不计入无注释项。"""
    groups = {}
    total = Counter()
    for path, state, num in rows:
        parts = path.split("/")
        name = "/".join(parts[:2]) if parts[0] == "OAI" else parts[0]
        item = Counter({"总数": 1, state: 1, "注释": num or 0})
        groups.setdefault(name, Counter()).update(item)
        total.update(item)

    def line(label, c):
        done = c["总数"] - c["待处理"]
        nums = (c["总数"], done, c["已译"], c["无注释"], c["仅含保留内容"], c["注释"], c["待处理"])
        return "| " + label + " | " + " | ".join(f"{n:,}" for n in nums) + " |"

    out = [
        "# Lean 中文注释进度",
        "",
        f'[返回批次说明](README.md) · [上游底本](https://github.com/openai/math/tree/{PIN}/lean)',
        "",
        "按上游源码路径分组。已收录数为含译文、无注释和仅含保留内容三列之和。"
        "保留内容包括版权声明、纯记号和工具指令。已译注释按出现次数计，其余各列按文件计。"
        "可点击已收录的目录查看副本。",
        "",
        "| 目录或文件 | 总数 | 已收录 | 含译文 | 无注释 | 仅含保留内容 | 已译注释 | 待处理 |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        line("**合计**", total),
    ]
    for name, counts in sorted(groups.items()):
        label = f"[{name}](lean/{name})" if counts["待处理"] < counts["总数"] else name
        out.append(line(label, counts))
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="与本地上游仓库的全部路径比对")
    parser.add_argument("--csv", type=Path, help="写出全量 CSV，目标文件须不存在")
    parser.add_argument("--next", type=int, default=10, help="列出前几项待处理路径")
    parser.add_argument("--prefix", default="", help="按 lean/ 下的路径前缀筛选")
    parser.add_argument("--report", action="store_true", help="将完整的分目录进度以 Markdown 输出")
    args = parser.parse_args()
    if args.report:
        if args.prefix or args.csv:
            parser.error("--report 不与 --prefix 或 --csv 合用")
        print(by_directory(inventory(args.upstream)), end="")
        return
    rows = [r for r in inventory(args.upstream) if r[0].startswith(args.prefix)]
    if args.csv:
        with args.csv.open("x", encoding="utf-8-sig", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(("相对 lean/ 的路径", "状态", "已译注释数"))
            writer.writerows(rows)
    print("共", len(rows), "项", dict(Counter(x[1] for x in rows)))
    print("已译注释", sum(x[2] or 0 for x in rows), "处")
    for path in [p for p, state, n in rows if n is None][:max(args.next, 0)]:
        print(path)


if __name__ == "__main__":
    main()

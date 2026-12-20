"""按锁定的比较器配置和成果清单生成或校验入口索引。只需标准库。"""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re

from verify import BASE, MANIFEST, PIN, SOURCE, digest, require


def main_results(text):
    # 只接受本版清单中三个同序、未加引号的标量字段。换版时须重新核对格式。
    require(text.count("\n  main_results:\n") == 1, "缺少或重复 main_results")
    body = text.split("\n  main_results:\n")[1].split("\nautomation:\n")[0]
    require(bool(body.strip()), "成果字段为空")
    result = []
    for entry in re.split(r"\n[ \t]*\n", body.strip("\n")):
        row = re.fullmatch(r"    - comparator_config: (\S+\.json)\n"
                           r"      declaration: (\S+)\n"
                           r"      file: (\S+\.lean)", entry)
        require(row, f"成果清单结构变化，请先核对 {entry[:80]}")
        result.append(row.groups())
    return result


def source(name):
    require(name in MANIFEST["files"], f"未登记 {name}")
    p = (SOURCE / name).resolve()
    require(SOURCE.resolve() in p.parents and p.is_file(), name)
    data = p.read_bytes()
    require(digest(data) == MANIFEST["files"][name]["sha256"], name)
    return data


def module(name):
    path = name.replace(".", "/") + ".lean"
    source(path)
    return path


def index():
    metadata = source("formalization.yaml").decode()
    require("\nreview:\n  status: unchecked" in metadata, "请更新评审状态")
    configs = {p.relative_to(SOURCE).as_posix(): json.loads(source(p.relative_to(SOURCE).as_posix()))
               for p in sorted((SOURCE / "ComparatorChallenges").rglob("*.json"))}
    require(set(configs) == {p for p in MANIFEST["files"]
                            if p.startswith("ComparatorChallenges/") and p.endswith(".json")},
            "配置清单不一致")
    results = main_results(metadata)
    declarations = defaultdict(list)
    files = set()
    for config, name, path in results:
        require(config in configs and name in configs[config]["theorem_names"], name)
        source(path)
        files.add(path)
        if path not in declarations[config]:
            declarations[config].append(path)

    tables = defaultdict(list)
    names = []
    solutions = set()
    for config, spec in configs.items():
        challenge = module(spec["challenge_module"])
        solution = module(spec["solution_module"])
        solutions.add(solution)
        names.extend(spec["theorem_names"])
        title = config.split("/")[1].removesuffix(".json")
        refs = " · ".join(f"[{i}](lean/{path})" for i, path in
                          enumerate(declarations.get(config, []), 1)) or "—"
        row = (f"| [{title}](lean/{challenge}) | [JSON](lean/{config}) | "
               f"[入口](lean/{solution}) | {len(spec['theorem_names'])} | {refs} |")
        tables[title[0].upper()].append((title, row))
    lines = [
        "# 比较器命题与证明入口总索引", "",
        "[返回进度](README.md) · [首批论文与声明行号](BATCH-0001.md) · "
        "[本地成果清单](lean/formalization.yaml) · "
        f"[上游成果清单](https://github.com/openai/math/blob/{PIN}/lean/formalization.yaml)", "",
        "## 按比较器配置查找", "",
        f"此表覆盖固定版本全部 **{len(configs)}** 份比较器配置。按命题文件名查找，点击“命题”查看原始问题，"
        f"点击“证明入口”查看配置指定的模块。名称较长时可用浏览器搜索。配置共列出 {len(names)} 个定理名，"
        f"去重后有 {len(set(names))} 个，涉及 {len(solutions)} 个不同的解答模块。"
        "入口可能只导入另一模块，故不保证定理在入口文件中直接声明。", "",
        f"上游 `formalization.yaml` 的 `main_results` 列出 {len(results)} 条记录，涉及 {len(declarations)} 份配置、"
        f"{len(files)} 个声明文件。最后一列按该清单链接到声明文件，同一配置引用同一文件时合并显示。"
        "空缺表示上游清单没有列出该配置。上游标注的评审状态为 `unchecked`。"
        "索引校验只检查文件、摘要和清单中的定理名，未运行 Comparator。", "",
        " · ".join(f"[{key}](#{key.lower()})" for key in sorted(tables)),
    ]
    for key, rows in sorted(tables.items()):
        lines.extend(["", f"## {key}", "", "| 命题 | 配置 | 证明入口 | 定理数 | 清单中的声明文件 |",
                      "| --- | --- | --- | ---: | --- |"])
        lines.extend(row for _, row in sorted(rows, key=lambda r: r[0].casefold()))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="重新生成 ENTRIES.md")
    output = BASE / "ENTRIES.md"
    result = index()
    if parser.parse_args().write:
        output.write_bytes(result.encode())
    require(output.read_text(encoding="utf-8") == result, "请核对入口并重新生成 ENTRIES.md")
    print("比较器入口及声明文件的路径和摘要一致。")


"""Check the Hellinger manuscript tables against the certificate inputs and replay receipt."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys


ROOT = Path(__file__).resolve().parents[2]
ORIGINAL = ROOT / "original/0236"
PROGRAM = ORIGINAL / "verification"
TRANSLATED = ROOT / "translated/0236"
RECORD = Path(__file__).with_name("arithmetic.json")
STEPS = ("environment", "compiler_version", "compile_interval", "interval_certificate",
         "profile_certificate", "profile_formula_audit", "central_band",
         "intermediate_bias", "large_bias")


def need(condition, what):
    if not condition:
        raise ValueError(what)


def read(path):
    return path.read_text(encoding="utf-8")


def inputs():
    blocks = re.findall(r"\x60{3}\n(.*?)\x60{3}", read(PROGRAM / "data/profile_tables.txt"), re.S)
    need(len(blocks) == 2, "profile_tables.txt")
    a, b = blocks
    coefficients = [list(map(int, row.split())) for row in a.strip().splitlines()]
    depths = [list(map(int, row.split())) for row in b.strip().splitlines()[1:]]
    need(len(coefficients) == len(depths) == 17, "17 组剖面数据")
    need([r[0] for r in coefficients] == [r[0] for r in depths], "剖面上端点")
    return coefficients, depths


def check_tables(source, coefficients, depths):
    s = read(source / "sections/scalar.tex")
    data = re.findall(r"\\noindent\\textbf\{(\d+):\}\s*([0-9,\s-]+)\.\\par", s)
    actual = [[int(endpoint), *map(int, values.split(","))] for endpoint, values in data]
    need(actual == coefficients, f"{source.name} 剖面或整数系数不符")
    rows = re.findall(r"(?m)^\s*(\d+(?:\s*&\s*\d+){6})\s*\\\\", s)
    need([list(map(int, x.split("&"))) for x in rows] == depths, f"{source.name} 表 5")
    a = read(source / "sections/induction.tex").replace("$", "")
    rows = re.findall(r"(?m)^\s*(\d+(?:\s*&\s*-?\d+){10})\s*\\\\", a)
    groups = [list(map(int, row.split("&"))) for row in rows]
    need(len(groups) == 7 and [x[0] for x in groups] == list(range(7)), "七组参数")
    start = 0
    plan = []
    for endpoint, *values in coefficients:
        row = next(g for g in groups if g[2] >= endpoint)
        need(row[1] <= start < endpoint, "区间跨组")
        plan.append((start, endpoint, row[5:]))
        start = endpoint
    need(start == 840, "归纳范围")
    return plan


def check_steps(r, expected):
    need(r["status"] == "pass" and r["source_sha256"] == expected, "复算源文件或状态")
    need(tuple(s["name"] for s in r["steps"]) == STEPS, "验证步骤不完整")
    for i, step in enumerate(r["steps"]):
        need(step["exit_code"] == 0 and step["status"] == "pass"
             and step["success_marker_found"] is True
             and (i in (1, 2) or bool(step["success_marker"])), step["name"])


def main(output=None):
    receipt = json.loads(read(RECORD))
    hashes = receipt["source_sha256"]
    need(len(hashes) == 11 and receipt["profile_count"] == 17, "复算覆盖范围")
    need(receipt["assertions_enabled"] is True and receipt["sympy"] == "1.14.0",
         "断言或 SymPy 版本")
    for name, digest in hashes.items():
        need(sha256((PROGRAM / name).read_bytes()).hexdigest() == digest, name)
    lineage = json.loads(read(PROGRAM / "provenance.json"))["programs"]
    need(len(lineage) == 6, "程序来源")
    for entry in lineage:
        need(entry["sha256"] == hashes[entry["file"]], entry["file"])
        need((entry["original_sha256"] == entry["sha256"]) == entry["byte_identical"],
             "来源表的旧版、现版散列与标志矛盾")
    check_steps(receipt, hashes)
    coefficients, depths = inputs()
    en = check_tables(ORIGINAL / "build", coefficients, depths)
    zh = check_tables(TRANSLATED, coefficients, depths)
    need(en == zh, "中英文剖面分组不一致")
    print("第 236 篇原稿、译稿及证书数据核对通过。17 个剖面，"
          f"{sum(len(row)-1 for row in coefficients)} 个整数系数，17 行细分深度和起始界。")
    if output is None:
        print("仅核对已存记录与输入。本次未重跑算术程序。")
        return
    result = json.loads(read(output / "verification.json"))
    check_steps(result, hashes)
    for old, step in zip(receipt["steps"], result["steps"]):
        need(step["success_marker"] == old["success_marker"], step["name"])
        marker = old["success_marker"]
        if marker:
            need(marker in read(output / step["stdout"]).splitlines(), step["name"])
    audit = json.loads(read(output / "profile_formula_audit.results.json"))
    need(audit["status"] == "pass" and audit["sympy_version"] == receipt["sympy"], "符号复算")
    rows = audit["rows"]
    need([(row["s0_thousandths"], row["s1_thousandths"], row["group"]) for row in rows]
         == zh, "重构程序与中英文七组参数不符")
    serial = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    need(sha256(serial).hexdigest() == receipt["profile_audit_sha256"], "重构数据不符")
    print("本次运行记录核对通过。六个算术程序全部成功，含 17 行符号重构。")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("recheck.py [verification-results]")
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else None)


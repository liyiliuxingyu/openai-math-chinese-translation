"""用整数及有理数复核八顶点实例中的完美匹配、紧割秩与熵差。

在 paper_updates 目录运行
python -I -B qa/0224/recheck.py original/0224/build/sections/10-examples.tex translated/0224/sections/10-examples.tex

只检查该例的有限运算。一般结论及其证明未作独立验证。
"""
import itertools
import json
import re
import sys
from fractions import Fraction as Q
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for i in range(len(v)):
            a = v[i]
            if not a:
                continue
            if i not in pivots:
                pivots[i] = [x / a for x in v]
                break
            v = [x - a * y for x, y in zip(v, pivots[i])]
    return len(pivots)


def verify(path):
    tex = Path(path).read_text(encoding="utf-8")
    block = re.sub(r"\s+", "", tex[tex.rindex(r"\subsection{"):])

    def listed(name):
        match = re.findall(re.escape(name) + r"&?=\\\{([0-9,]+)\\\}", block)
        check(len(match) == 1, f"ambiguous or missing {name}")
        entries = match[0].split(",")
        check(len(entries) == len(set(entries)), f"duplicate entries for {name}")
        return frozenset(entries)

    vertices = frozenset("01234567")
    edges = sorted(listed("E"))
    check(len(edges) == 12 and all(len(e) == 2 and e[0] < e[1]
          and set(e) <= vertices for e in edges), "edge support")
    check(all(sum(v in e for e in edges) == 3 for v in vertices), "regularity")

    def cut(s):
        return frozenset(e for e in edges if len(set(e) & s) == 1)

    sides = [listed(x) for x in "TU"]
    check(sides == [set("234"), set("567")], "printed triangles")
    cuts = [cut(s) for s in sides]
    check(cuts == [listed(r"\delta(T)"), listed(r"\delta(U)")], "triangle cuts")
    all_pm = {frozenset(q) for q in itertools.combinations(edges, 4)
              if set("".join(q)) == vertices}
    labels = ["M_1", "M_2", "M_3", "N_1", "N_2"]
    data = {label: listed(label) for label in labels}
    check(len(all_pm) == 5 and all_pm == set(data.values()), "matching list")
    crossing = {label: [len(q & c) for c in cuts] for label, q in data.items()}
    check(crossing["N_1"][0] == crossing["N_2"][1] == 3, "excluded matchings")
    check(all(z >= 1 for pair in crossing.values() for z in pair), "positive crossings")
    # 各割的平均穿越次数为一，故穿越次数更大的匹配概率为零。余下三个匹配互不交叠，概率各为 1/3。
    check(all(Q(len(c), 3) == 1 for c in cuts), "mean crossing")
    support = [q for label, q in data.items() if crossing[label] == [1, 1]]
    check(len(support) == 3 and all(sum(e in q for q in support) == 1 for e in edges),
          "disjoint cover and uniform probabilities")
    tight = []
    for k in range(1, len(vertices), 2):
        for side in itertools.combinations(sorted(vertices), k):
            c = cut(set(side))
            check(len(c) >= 3, "odd cut violation")
            if len(c) == 3:
                tight.append([int(e in c) for e in edges])
    r = rank(tight)
    check(r == 10 and len(edges) - r == 2, "tight cut rank and face dimension")
    expF = Q(3) ** (len(edges) // 3)
    expB = Q(3, 2) ** (2 * len(edges) // 3)
    expH = Q(len(support))
    check(expF / expB == Q(4, 3) ** 4 == Q(256, 81) > expH, "coefficient-one failure")
    check(expF / expB / expH == Q(256, 243), "entropy gap")
    for term in [r"H(x)=\ln3", r"F(x)-B(x)=4\ln(4/3)>\ln3",
                 "(4/3)^4=256/81>3", r"\ln(256/243)>0"]:
        check(term in block, f"missing formula {term}")
    return dict(edges=len(edges), perfect_matchings=len(all_pm), crossings=crossing,
                tight_cut_rank=r, face_dimension=len(edges) - r, expF=str(expF),
                expB=str(expB), expH=str(expH), exp_gap=str(expF / expB / expH))


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("Pass one or more paths to 10-examples.tex")
    results = [verify(path) for path in sys.argv[1:]]
    check(all(item == results[0] for item in results), "results disagree")
    print(json.dumps(dict(checked_files=len(results), **results[0]), sort_keys=True))

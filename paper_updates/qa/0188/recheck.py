#!/usr/bin/env python3
"""独立复算第188篇附录的有限域秩证书。需要 Python 3.8+，仅用标准库。

用法：python -I -B recheck.py 英文附录.tex [中文附录.tex]
只读附录文本，不运行 TeX。按表中指定的行列在 F_7 上重建矩阵并核对。
这不是论文所述的 verify_certificate.py。它不验证特征零提升、实结构、
光滑弧的存在性、半正定性或论文定理的证明。
"""

import argparse
import hashlib
import json
import re
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path

P = 7
WEIGHTS = (0, 5, 1, 9, 2, 8, 4, 6)
POINT = (1, 6, 6, 0, 3, 0, 2, 5)
TANGENT = (2, 0, 0, 0, 3, 6, 1, 4, 1, 6, 0, 3, 0, 5, 2, 2, 0, 0, 4, 0, 6) + (0,) * 14
RANKS = [
    [17, 11, 16, 11, 16, 11, 16, 11, 16, 11, 136],
    [8, 8, 9, 8, 9, 8, 9, 8, 9, 8, 84],
    [32, 28, 32, 29, 32, 28, 32, 29, 32, 28, 302],
    [65, 58, 66, 60, 66, 58, 66, 60, 66, 58, 623],
]


def check(actual, expected, name):
    if actual != expected:
        raise ValueError(f"{name}: got {actual}, expected {expected}")


def entries(s):
    return [int(x) for x in re.findall(r"-?\d+", s)]


def read_tables(source):
    """按标签抽取输入和校验值。矩阵本身由单项式运算重建。"""
    def equation(name):
        label = r"\label{eq:certificate-" + name + "}"
        check(source.count(label), 1, label)
        return source.split(label)[0].rsplit(r"\begin{equation}", 1)[1]

    check(entries(equation("weights")), list(WEIGHTS) + [10], "weights")
    check(entries(equation("point")), list(POINT), "point")
    check(entries(equation("pivots")), [1, 2, 0, 8, 1, 3], "pivot choices")
    check(entries(equation("tangent-moments")), list(TANGENT[:21]) + [0, 0, 14], "T1")
    check(re.findall(r"\d{4}", equation("zero-quartics")), QUARTICS[0], "quartic order")
    tables = re.findall(r"\\midrule(.*?)\\bottomrule", source, re.S)
    rows = [[line.strip().rstrip("\\").replace("$", "").replace("{:}", ":").replace(
        "\\ ", "").split("&") for line in table.strip().splitlines()] for table in tables]
    check([len(t) for t in rows], [10, 6, 6, 6], "table sizes")
    for table in rows:
        check([int(row[0]) for row in table], list(range(len(table))), "table weights")
    dimensions = re.findall(r"(\d+)\\times(\d+)", source)
    sizes = [(int(a), int(b)) for a, b in dimensions if int(a) in (31, 35)]
    check(len(sizes), 6, "D sizes")
    e_pivots = entries(equation("pivot-example").split(r"\begin{gathered}")[1])
    # G_2 的例子位于 E 的例子前一个未编号的行间公式中。
    prefix = source.split(r"\label{eq:certificate-pivot-example}")[0]
    example = prefix.rsplit(r"\[", 1)[1].split(r"\]")[0]
    pivots = [entries(example), e_pivots]
    check(list(map(len, pivots)), [8, 32], "pivot counts")
    rank_rows = [entries(line) for line in equation("rank-sums").splitlines()
                 if line.count("&") == 11 and r"\hline" not in line]
    check([row[-11:] for row in rank_rows], RANKS, "rank table")
    return rows, sizes, pivots


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(m):
    return [list(row) for row in zip(*m)]


def sub(m, rows, cols):
    return [[m[i][j] for j in cols] for i in rows]


def multiply(a, b):
    check(len(a[0]), len(b), "matrix product")
    columns = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) % P for col in columns] for row in a]


def add(a, b, sign=1):
    check([len(row) for row in a], [len(row) for row in b], "matrix sum")
    return [[(x + sign * y) % P for x, y in zip(u, v)] for u, v in zip(a, b)]


def eliminate(a, rhs=None):
    """从上到下选择主元，返回带符号的主元和经过相同行变换的附加列。"""
    m, n = len(a), len(a[0])
    if rhs is None:
        rhs = [[] for _ in a]
    check(len(rhs), m, "rhs size")
    b = [row[:] + r[:] for row, r in zip(a, rhs)]
    pivots = []
    for j in range(n):
        i = len(pivots)
        k = next((k for k in range(i, m) if b[k][j]), None)
        if k is None:
            continue
        b[i], b[k] = b[k], b[i]
        t = b[i][j]
        pivots.append(t if k == i else -t)
        scale = pow(t, -1, P)
        b[i] = [(x * scale) % P for x in b[i]]
        for h in range(m):
            if h != i and b[h][j]:
                c = b[h][j]
                b[h] = [(x - c * y) % P for x, y in zip(b[h], b[i])]
        if i + 1 == m:
            break
    return pivots, [row[n:] for row in b]


def rank(a):
    return len(eliminate(a)[0])


def minor(a, n, determinant, name):
    check((len(a), len(a[0])), (n, n), name + " size")
    pivots, inv = eliminate(a, identity(n))
    check(len(pivots), n, name + " nonsingularity")
    check(prod(pivots) % P, determinant, name + " det")
    check(multiply(a, inv), identity(n), name + " inverse")
    return inv, pivots


def supported_solution(a, selected, rhs):
    """解 aX=-rhs，限制 X 仅在指定主元行上非零。"""
    n = len(a[0])
    pivots, values = eliminate(sub(a, range(len(a)), selected), rhs)
    check(len(pivots), len(selected), "basis pivot")
    x = [[0] * len(rhs[0]) for _ in range(n)]
    for index, row in zip(selected, values):
        x[index] = [-v % P for v in row]
    return x


def kernel_basis(a, selected):
    n = len(a[0])
    free = [j for j in range(n) if j not in selected]
    z = sub(identity(n), range(n), free)
    return add(z, supported_solution(a, selected, multiply(a, z)))


def monomials(degree):
    blocks = [[] for _ in range(10)]
    for s in combinations_with_replacement("01234567", degree):
        blocks[sum(WEIGHTS[int(c)] for c in s) % 10].append("".join(s))
    return blocks


QUADRATICS, QUARTICS = monomials(2), monomials(4)
VALUES = {q: prod(POINT[int(c)] for c in q) % P for block in QUADRATICS for q in block}
DERIVATIVE = dict(zip(QUARTICS[0], TANGENT))


def moments(rows, cols, derivative=False):
    def entry(q, r):
        key = "".join(sorted(q + r))
        if derivative:
            return DERIVATIVE.get(key, 0)
        return (1 + VALUES[q] * VALUES[r]) % P if key in DERIVATIVE else 0
    return [[entry(q, r) for r in cols] for q in rows]


def bases(table):
    all_q = sorted(q for block in QUADRATICS for q in block)
    check(rank(moments(all_q, all_q)), 20, "rank T")
    l = all_q[:8]
    check(l, ["0" + str(i) for i in range(8)], "L")
    minor(moments(l, l), 8, 6, "T|L")
    pivots = [[0, 2] if i in (0, 8) else [0, 1] for i in range(10)]
    J, dJ, N, dN, linear = [], [], [], [], []
    for i, block in enumerate(QUADRATICS):
        opp = (-i) % 10
        peer = QUADRATICS[opp]
        t, dt = moments(peer, block), moments(peer, block, True)
        n = len(block)
        basis = kernel_basis([[1] * n, [VALUES[q] for q in block]], pivots[i])
        j_dot = supported_solution(sub(t, pivots[opp], range(n)), pivots[i],
                                   sub(multiply(dt, basis), pivots[opp], range(n - 2)))
        check(table[i][1].split(","), block, f"I_{i}")
        check(["".join(map(str, c)) for c in transpose(basis)], table[i][2].split(","), f"J_{i}")
        check(rank(multiply(t, basis)), 0, f"TJ_{i}")
        check(rank(add(multiply(t, j_dot), multiply(dt, basis))), 0, f"(TJ)'_{i}")
        own_l = [j for j, q in enumerate(block) if q.startswith("0")]
        dual_l = [j for j, q in enumerate(peer) if q.startswith("0")]
        check(len(own_l), int(i not in (3, 7)), "L coordinate")
        check(own_l, dual_l, "L coordinate in opposite weight")
        if own_l:
            row = sub(t, dual_l, range(n))
            drow = sub(dt, dual_l, range(n))
            b = kernel_basis(row, own_l)
            b_dot = supported_solution(row, own_l, multiply(drow, b))
            check(rank(multiply(row, b)), 0, f"T(L,N_{i})")
            check(rank(add(multiply(row, b_dot), multiply(drow, b))), 0, f"T(L,N_{i})'")
        else:
            b, b_dot = identity(n), [[0] * n for _ in range(n)]
        J.append(transpose(basis))
        dJ.append(transpose(j_dot))
        N.append(transpose(b))
        dN.append(transpose(b_dot))
        linear.append([identity(n)[j] for j in own_l if block[j] != "00"])
    check([sum(map(len, group)) for group in (J, N, linear)], [16, 28, 7], "basis counts")
    return J, dJ, N, dN, linear

def products(w, first, second, symmetric=False):
    index = {key: k for k, key in enumerate(QUARTICS[w])}
    columns = []
    for i, left in enumerate(first):
        j = (w - i) % 10
        for k, u in enumerate(left):
            for h, v in enumerate(second[j]):
                if symmetric and (i, k) > (j, h):
                    continue
                column = [0] * len(index)
                for q, x in zip(QUADRATICS[i], u):
                    for r, y in zip(QUADRATICS[j], v):
                        pos = index["".join(sorted(q + r))]
                        column[pos] = (column[pos] + x * y) % P
                columns.append(column)
    return transpose(columns)


def retained(n, omissions):
    # 论文所有指标以一为起点，冒号表示包含两端的整数区间。
    omitted = []
    for spec in omissions.split(","):
        ends = [int(s) for s in spec.split(":")]
        omitted.extend(range(ends[0] - 1, ends[-1]))
    check(omitted, sorted(set(omitted).intersection(range(n))), "omission indices")
    return [k for k in range(n) if k not in omitted]


def verify_minors(w, tables, pivots, g1, g2, d, d1, bordered):
    _, omit, n1, det1, omit2, n2, det2 = tables[1][w]
    r1 = retained(len(g1), omit)
    c2 = retained(len(g2[0]), omit2)
    minor([g1[i] for i in r1], int(n1), int(det1), "G1")
    _, p2 = minor(sub(g2, range(len(g2)), c2), int(n2), int(det2), "G2")
    _, rr, ss, ne, de = tables[2][w]
    m, n = len(d), len(d[0])
    r, s = retained(m, rr), retained(n, ss)
    inv, pe = minor(sub(d, r, s), int(ne), int(de), "E")
    if w == 0:
        check([p2, pe], pivots, "signed pivot lists")
    _, rr2, ss2, expected, dz = tables[3][w]
    u, v = [k - 1 for k in entries(rr2)], [k - 1 for k in entries(ss2)]
    check((len(u), len(v)), (1, 1) if w == 0 else (2, 2), "corner shape")
    check(set(r).intersection(u) | set(s).intersection(v), set(), "border indices")
    # Z = (D1[u,v] - D1[u,s] E^-1 A) - B E^-1 (D1[r,v] - D1[r,s] E^-1 A)
    ia = multiply(inv, sub(d, r, v))
    bi = multiply(sub(d, u, s), inv)

    def residual(i):
        return add(sub(d1, i, v), multiply(sub(d1, i, s), ia), -1)

    z = add(residual(u), multiply(bi, residual(r)), -1)
    check(z, [entries(row) for row in expected.split(";")], "corner Z")
    minor(z, len(u), int(dz), "Z")
    # 独立消元复核加边行列式。此行、列次序使符号为正。
    big = sub(bordered, r + [m + i for i in r + u], s + [n + j for j in s] + v)
    det = int(de) ** 2 * int(dz) % P
    big_pivots, _ = eliminate(big)
    check(len(big_pivots), 2 * len(r) + len(u), "bordered minor size")
    check(prod(big_pivots) % P, det, "bordered determinant")
    return [int(det1), int(det2), int(de), int(dz), det]


def verify(source):
    tables, dimensions, pivots = read_tables(source)
    j, dj, n, dn, linear = bases(tables[0])
    ranks, dets = [], []
    for w, block in enumerate(QUARTICS):
        jj = products(w, j, j, True)
        if w == 0:
            check(len(jj[0]), 17, "weight-zero product count")
            check(multiply([TANGENT], jj), [[0] * 17], "T1|J x J")
        g1 = [x for q, x in zip(block, jj) if "0" not in q]
        g2 = [x for q, x in zip(block, products(w, j, linear)) if q.count("0") == 1]
        d = products(w, j, n)
        d1 = add(products(w, dj, n), products(w, j, dn))
        zero = [0] * len(d[0])
        bordered = [row + zero for row in d] + [left + right for left, right in zip(d1, d)]
        actual = [rank(a) for a in (g1, g2, d, bordered)]
        check(actual, [row[w] for row in RANKS], f"ranks for weight {w}")
        ranks.append(actual)
        if w < 6:
            check((len(d), len(d[0])), dimensions[w], f"D dimensions for weight {w}")
            dets.append(verify_minors(w, tables, pivots, g1, g2, d, d1, bordered))
    totals = [sum(row) for row in transpose(ranks)]
    check(totals, [136, 84, 302, 623], "rank sums")
    return {
        "field": "F_7",
        "rank_T": 20,
        "det_T_on_L": 6,
        "dim_J_and_H0": [16, 28],
        "tangent_pairings_checked": 17,
        "signed_pivots_G2_E_at_weight_0": pivots,
        "det_G1_G2_E_Z_bordered_by_weight_0_to_5": dets,
        "rank_G1_G2_D_bordered_by_weight_0_to_9": ranks,
        "total_ranks": totals,
        "bordered_rank_minus_twice_D": totals[3] - 2 * totals[2],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("appendices", type=Path, nargs="+")
    paths = parser.parse_args().appendices
    files = []
    answer = None
    for path in paths:
        data = path.read_bytes()
        result = verify(data.decode("utf-8-sig"))
        if answer is not None:
            check(result, answer, "cross-file comparison")
        answer = result
        files.append({"name": path.name, "sha256": hashlib.sha256(data).hexdigest()})
    print(json.dumps({"scope": "finite-field arithmetic only", "files": files,
                      "checks": answer}, ensure_ascii=True))


if __name__ == "__main__":
    main()

"""第 763 篇的有限算例，均使用整数或有理数。未验证一般定理或极限过程。"""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
TYPES = ((0, {0, 1}), (0, {1, 2}), (1, {0, 1}))


def check(ok, context):
    if not ok:
        raise ValueError(context)


def inputs():
    fragments = [
        r"({\a+\x},{1-(2*\x-1)^4})",
        r"\varrho=175/256",
        r"[1/8,7/8]",
        r"\frac{\mathbb E[(x-x')^2(x+x')]}{2\Delta^2}",
        r"\frac{\mathbb E[(x-x')^2xx'(x+x')]}{2\Delta^2}",
        r"(0,\{0,1\}),\qquad(0,\{1,2\}),\qquad(1,\{0,1\})",
        r"x\mapsto -x-h",
        r"\operatorname{Sym}^2 V_\ell A & (a_v(A)^2+a_{v,2}(A))/(2q_v) & M_A^-",
        r"\bigwedge^2 V_\ell A & (a_v(A)^2-a_{v,2}(A))/(2q_v) & M_A^+",
        r"e(e(x,z)y,w)=e(z,-e(y,w)x)",
    ]
    signs = []
    for rel in ("original/0763/build/main.tex", "translated/0763/main.tex"):
        src = (ROOT / rel).read_text(encoding="utf-8")
        compact = "".join(src.split())
        for t in fragments:
            check("".join(t.split()) in compact, (rel, t))
        arrays = re.findall(r"\\begin\{array\}\{c\|rrrr\|rrrr\}(.*?)\\end\{array\}", src, re.S)
        check(len(arrays) == 1, rel)
        signs.append(["".join(re.findall(r"&\s*([+-])", line))
                      for line in arrays[0].splitlines() if re.search(r"&\s*[+-]", line)])
    return signs


def threshold():
    def f(x):
        return 1 - (2 * x - 1) ** 4
    a, b = Q(1, 8), Q(7, 8)
    check(f(a) == f(b) == Q(175, 256) and f(0) == f(1) == 0, "图 4 端点")
    for k in range(257):
        x = Q(k, 256)
        check((f(x) >= Q(175, 256)) == (a <= x <= b), ("图 4", x))


def moment_determinants():
    """第 8 节导数的奇偶分块，分别比较矩、协方差与独立双样本表达式。"""
    count = 0
    for sign, length in product((1, -1), (2, 3, 4, 5)):
        for raw in combinations(range(8, 17), length):
            x = [sign * Q(t, 8) for t in raw]
            w = [Q(i + 1, sum(range(1, length + 1))) for i in range(length)]
            mu = [sum(p * t**k for p, t in zip(w, x)) for k in range(5)]
            var = mu[2] - mu[1]**2
            check(var > 0, "方差")
            c = [(mu[k + 1] - mu[1] * mu[k]) / var for k in range(4)]
            for k in (0, 1):
                det = mu[k] * c[k + 2] - mu[k + 2] * c[k]
                dual = sum(w[i] * w[j] * (a - b)**2 * (a + b) * (a * b)**k
                           for i, a in enumerate(x) for j, b in enumerate(x)) / (2 * var)
                check(det == dual and abs(det) >= 2, (x, w, k))
                count += 1
    return count


def cm_surfaces(signs):
    """例 9.14，群元素用 r^i s^j 表示，曲面内部编号为 0、1、2。"""
    lines = list(product(range(3), range(4)))

    def act(line, i, j=0):
        a, x = line
        h = TYPES[a][0]
        return a, (i + (-x - h if j else x)) % 4

    def sign(line):
        a, x = line
        return 1 if x in TYPES[a][1] else -1

    rows = {x: tuple(sign(act(x, i, j)) for j in (0, 1) for i in range(4)) for x in lines}
    chosen = ((0, 0), (1, 0), (2, 1), (2, 2))
    table = ["".join("+" if v == 1 else "-" for v in rows[x]) for x in chosen]
    check(signs == [table, table], "两份稿件的符号表")
    for a in range(3):
        check(len({rows[a, x][:2] for x in range(4)}) == 4, a)
        for x in range(4):
            u, v = rows[a, x][:2]
            check(rows[a, x][4:6] == ((v, u), (-v, -u), (-u, v))[a], (a, x))

    def balanced(k):
        return {frozenset(q) for q in combinations(lines, k)
                if all(sum(rows[x][i] for x in q) == 0 for i in range(8))}
    pairs, four = balanced(2), balanced(4)
    check(pairs == {frozenset((x, act(x, 2))) for x in lines}, "共轭对")
    prod = {a | b for a, b in combinations(pairs, 2) if not a & b}
    extra = {frozenset(act(x, i) for x in chosen) for i in range(4)}
    check(len(pairs) == 6 and len(prod) == 15 and len(extra) == 4, "基数")
    check(not prod & extra and four == prod | extra, "全部平衡四元组")


def rosati():
    """第 10 节辛配对下的因子交换，以及迹的正负号。"""
    for half in (1, 2, 3):
        n = 2 * half
        def e(i, j):
            return int(i + half == j) - int(j + half == i)
        for i, j, k, m in product(range(n), repeat=4):
            check(e(i, k) * e(j, m) == -e(j, m) * e(k, i), "伴随")
        roots = tuple(range(-half, half))
        diagonal = sum(x * x for x in roots)
        ext = sum(x * y for x, y in combinations(roots, 2))
        sym = ext + diagonal
        check(2 * sym == sum(roots)**2 + diagonal, "对称平方")
        check(2 * ext == sum(roots)**2 - diagonal, "外平方")


if __name__ == "__main__":
    tables = inputs()
    threshold()
    checked = moment_determinants()
    cm_surfaces(tables)
    rosati()
    print(f"图 4 核对 257 点，行列式核对 {checked} 次，四元组 19 = 15 + 4，辛空间维数 2、4、6。")

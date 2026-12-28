"""第 3 节的有理系数及第 5 节的两个有限群样例。未检验极限和全称命题。"""
from fractions import Fraction
from itertools import permutations
from pathlib import Path


def require(condition):
    if not condition:
        raise ValueError("第 757 篇样例核对失败")


def inputs(root):
    sample = r"(\log 3)\int_1^{3/2}\frac{du}{3u^2}=\frac{\log 3}{9}."
    mean = r"\int_G\chi_\tau(g)\rho(g)^{-1}\,dg=\one_{\{\rho=\tau\}}\,\Id/k ."
    for file in ("original/0757/build/main.tex", "translated/0757/main.tex"):
        src = "".join((root / file).read_text(encoding="utf-8").split())
        for fragment in (sample, mean):
            require(src.count("".join(fragment.split())) == 1)


def overlap():
    a, b = 1, Fraction(3, 2)
    lower, upper = max(a, Fraction(3, 3)), min(b, Fraction(9, 6))
    require((lower, upper) == (a, b))
    require((Fraction(1, lower) - Fraction(1, upper)) / 3 == Fraction(1, 9))


def representation(g, kind):
    if kind == 0:
        return ((1,),)
    if kind == 1:
        inversions = sum(g[i] > g[j] for i in range(3) for j in range(i + 1, 3))
        return (((-1) ** inversions,),)
    # 坐标和为零的子空间，基为 e_0-e_2 和 e_1-e_2。
    return tuple(tuple(int(g[j] == i) - int(g[2] == i) for j in range(2)) for i in range(2))


def symmetric_group():
    group = list(permutations(range(3)))
    for tau in range(3):
        k = len(representation(group[0], tau))
        for rho in range(3):
            dim = len(representation(group[0], rho))
            matrix = [[0] * dim for _ in range(dim)]
            for g in group:
                m = representation(g, tau)
                chi = sum(m[i][i] for i in range(k))
                inv = representation(tuple(g.index(i) for i in range(3)), rho)
                for i in range(dim):
                    for j in range(dim):
                        matrix[i][j] += chi * inv[i][j]
            for i in range(dim):
                for j in range(dim):
                    require(Fraction(matrix[i][j], len(group)) ==
                            Fraction(int(tau == rho and i == j), k))


def cyclic_group():
    # 基 1, ω，按 ω² = -1 - ω 精确累加。两个非实特征标互为共轭。
    roots = ((1, 0), (0, 1), (-1, -1))
    for tau in range(3):
        for rho in range(3):
            real, omega = zip(*(roots[(g * (tau - rho)) % 3] for g in range(3)))
            require((Fraction(sum(real), 3), sum(omega)) == (int(tau == rho), 0))


if __name__ == "__main__":
    inputs(Path(__file__).resolve().parents[2])
    overlap()
    symmetric_group()
    cyclic_group()
    print("0757  中英两式，重叠积分系数 1/9，S3、C3 各 9 对不可约表示。")

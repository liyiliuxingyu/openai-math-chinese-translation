"""Finite spot checks of §§2 and 9 of 238. No full algorithm or proof verification."""
from bisect import bisect_left
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path
import re


def check_source():
    base = Path(__file__).resolve().parents[2]
    for root in [base / "original/0238/build", base / "translated/0238"]:
        def read(name):
            return re.sub(r"\s+", "", (root / "sections" / name).read_text(encoding="utf-8"))

        geometry = read("02-geometry.tex")
        assert r"\conn_r(\alpha)=|s_1^--r^-|+\sum_{i=1}^{m-1}|s_{i+1}^--s_i^+|+|s_m^+-r^+|" in geometry
        assert r"c(I,r)&\le\sum_ic(I_i,s_i)+\conn_r(\alpha)" in geometry
        assert r"|z(I,r)|&\le\sum_i|z(I_i,s_i)|+\conn_r(\alpha)" in geometry
        sampler = read("09-numerics.tex")
        assert r"\frac{2}{j+2}\prod_{k=j+1}^{K-1}\frac{k}{k+2}=\frac{2(j+1)}{K(K+1)}" in sampler
        assert r"$(j+1)(j+2)/2\geR$" in sampler
        assert r"\xi_j=\frac{2}{j+2}" in sampler


@cache
def cost(x, y):
    """Exact unit-cost dynamic programming, retaining the previous row."""
    row = list(range(len(y) + 1))
    for i, a in enumerate(x, 1):
        nxt = [i]
        for j, b in enumerate(y, 1):
            nxt.append(min(nxt[-1] + 1, row[j] + 1, row[j - 1] + (a != b)))
        row = nxt
    return row[-1]


def check_connections():
    words = ["".join(v) for size in range(4) for v in product("01", repeat=size)]
    cases = gaps = overlaps = ordered = 0
    for y in words:
        ranges = [(a, b) for a in range(len(y) + 1) for b in range(a, len(y) + 1)]
        for x in words:
            for r, s, t in product(ranges, repeat=3):
                p, q = r
                a, b = s
                c, d = t
                link = abs(a - p) + abs(c - b) + abs(d - q)
                parent = cost(x, y[p:q])
                net = abs(q - p - len(x))
                assert net <= parent
                for cut in range(len(x) + 1):
                    child = cost(x[:cut], y[a:b]) + cost(x[cut:], y[c:d])
                    variation = abs(b - a - cut) + abs(d - c - (len(x) - cut))
                    assert parent <= child + link and net <= variation + link
                    cases += 1
                    gaps += c > b
                    overlaps += max(a, c) < min(b, d)
                    ordered += c == b
    assert cases == 437031 and min(gaps, overlaps, ordered) > 0
    return cases, gaps, overlaps, ordered


def check_sampler():
    # Use the step-by-step updates, independent of the triangle-number inverse sampler.
    weights = []
    cases = 0
    for size in range(1, 65):
        step = Fraction(2, size + 1)
        weights = [(1 - step) * w for w in weights] + [step]
        upper = size * (size + 1) // 2
        boundaries = [(j + 1) * (j + 2) // 2 for j in range(size)]
        counts = [0] * size
        for r in range(1, upper + 1):
            counts[bisect_left(boundaries, r)] += 1
        assert sum(weights) == 1
        assert [Fraction(x, upper) for x in counts] == weights
        assert all(w == Fraction(2 * (j + 1), size * (size + 1)) for j, w in enumerate(weights))
        cases += upper
    assert cases == 45760
    return cases


if __name__ == "__main__":
    check_source()
    print("connections, forward jumps, overlaps, adjoining endpoints =", check_connections())
    print("mixture samples enumerated =", check_sampler())


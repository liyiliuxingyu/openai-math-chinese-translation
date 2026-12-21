"""Finite tests for 0290. No claims about convergence or general systems."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import re


def changing_length():
    """Eq. (2.3) on all 9-term sign sequences and pairs of lengths."""
    checked = 0
    for seq in product((-1, 1), repeat=9):
        avg = {n: Q(sum(seq[:n]), n) for n in range(1, len(seq) + 1)}
        for m, n in combinations(avg, 2):
            assert abs(avg[n] - avg[m]) <= Q(2 * abs(m - n), max(m, n))
            checked += 1
    return checked


def three_groups():
    """Condition on the original bit, the parity of three iid fair bits."""
    triples = list(product(range(2), repeat=3))
    for bit in range(2):
        selected = [x for x in triples if sum(x) % 2 == bit]
        for k in [1, 2]:
            for indices in combinations(range(3), k):
                counts = Counter(tuple(x[i] for i in indices) for x in selected)
                assert len(counts) == 2 ** k
                assert set(counts.values()) == {len(selected) // 2 ** k}
        # (4.3), density of the selected triple relative to the product.
        p = Q(len(selected), len(triples))
        rho = [Q(int(x in selected), p) for x in triples]
        assert sum(rho) / len(triples) == 1
        assert all(0 <= p * x <= 1 for x in rho)
        assert sum(p * x for x in rho) / len(triples) == p
        assert sum((p * x) ** 2 for x in rho) / len(triples) <= p


def row_column():
    """Finite fibres with nonuniform masses, pooling e by R, cf. (6.6-8)."""
    beta = [Q(k, 10) for k in (1, 2, 3, 4)]
    R = [0, 0, 1, 1]
    alpha = [sum(b for r, b in zip(R, beta) if r == p) for p in range(2)]
    m = [Q(k, 6) for k in (1, 2, 3)]
    assert sum(beta) == sum(alpha) == sum(m) == 1
    u = [[Q(k) for k in row] for row in [(1, 2, -1), (1, -3, 1),
                                         (4, -2, 0), (-1, 2, 2)]]
    g = [[sum(b * v[y] for r, b, v in zip(R, beta, u) if r == p) / alpha[p]
          for y in range(len(m))] for p in range(len(alpha))]

    def dot(f, h):
        return sum(a * b * c for a, b, c in zip(f, h, m))

    # Conditional expectation given R(e) commutes with pairing with g(p).
    for f in g:
        for p, mass in enumerate(alpha):
            lhs = sum(b * dot(f, v) for r, b, v in zip(R, beta, u) if r == p)
            assert lhs == mass * dot(f, g[p])
    # Nonzero random vector need not have a nonzero pairing on every pair.
    f, h = [2, -1, 0], [1, 1, -1]
    assert dot(f, h) == 0 and dot(f, f) > 0 and dot(h, h) > 0
    assert sum(a * b * dot(v, z) ** 2 for a, v in zip(alpha, g)
               for b, z in zip(beta, u)) > 0


def cluster():
    """Eq. (A.4) with the exception graph defined by the actual threshold."""
    vectors = [(1, 0), (0, 1), (-1, 0), (0, -1), (Q(3, 5), Q(4, 5)), (0, 0)]

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    checked = 0
    for eta in [Q(0), Q(3, 5), Q(4, 5)]:
        degree = max(sum(1 for v in vectors if u != v and abs(dot(u, v)) > eta)
                     for u in vectors)
        for size in range(1, len(vectors) + 1):
            for group in combinations(vectors, size):
                total = [sum(x) for x in zip(*group)]
                assert Q(dot(total, total), size ** 2) <= Q(1 + degree, size) + eta
                checked += 1
    return checked


def square():
    base = Path(__file__).resolve().parents[2]
    orig = base / 'original/0290/build/figures/square.tex'
    translated = base / 'translated/0290/figures/square.tex'
    before, after = (p.read_text(encoding="utf-8") for p in (orig, translated))
    # Compare the actual grid including the two axes and all colour boxes.
    grids = [re.search(r"\\begin\{array\}.*?\\end\{array\}", x, re.S)[0]
             for x in (before, after)]
    assert grids[0].replace("row parameter", "行参数") == grids[1]
    assert grids[1].count("blue!10") == grids[1].count("green!12") == 4
    assert grids[1].count(r"\fcolorbox{black}{yellow!25}{$y_{bb}$}") == 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    square()
    three_groups()
    row_column()
    print("0290 OK: figure 1, parity, fibre pairings,", changing_length(),
          "length comparisons,", cluster(), "exception-graph bounds")


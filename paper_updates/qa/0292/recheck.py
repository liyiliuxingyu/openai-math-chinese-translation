"""Finite exact examples for §§2–5 of paper 0292. No convergence proof."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd, lcm, prod
from pathlib import Path
import re


def example():
    base = Path(__file__).resolve().parents[2]
    examples = []
    for folder in ("original/0292/build", "translated/0292"):
        tex = (base / folder / "sections/local.tex").read_text(encoding="utf-8")
        row, = re.findall(r"\(b_0,b_1,b_2,b_3\)=\(([\d,]+)\)", tex)
        examples.append(tuple(map(int, row.split(","))))
    assert examples[0] == examples[1] == (0, 6, 10, 15)
    return examples[0]


def polygon(b, e):
    # §3.2. Intersect all boundary lines. Include mixed signs and verify that
    # the boundary-normal inverse is bounded by the coefficient in (3.8).
    eb = sum(abs(j) for j in e)
    rho = Q(1, 400)
    assert rho * (2 + max(map(abs, b)) * eb) < 1
    corners = set()
    for i, j in combinations(b, 2):
        for v, w in product((-rho, rho), repeat=2):
            t = (w - v) / (j - i)
            x = v - i * t
            if max(abs(x + k * t) for k in b) <= rho:
                corners.add((x, t))
                assert abs(t) <= rho * eb
    assert len(corners) == 4
    a, *rest = sorted(corners)
    d = (-a[0], -a[1])
    rest.remove(d)
    cycle = [a, rest[0], d, rest[1], a]
    twice = sum(x * v - t * u for (x, t), (u, v) in zip(cycle, cycle[1:]))
    assert abs(twice) / 2 == 4 * rho**2 / (max(b) - min(b))
    for m, n in product(range(-3, 4), repeat=2):
        p = [m + k * n for k in b]
        assert p[0] == m and sum(a * u for a, u in zip(e, p)) == n
        for x, t in corners:
            # Halving puts the point strictly inside, away from null boundaries.
            delta = [(x + k * t) / 2 for k in b]
            assert max(map(abs, delta)) < rho
            assert t / 2 == sum(a * u for a, u in zip(e, delta))
            assert all(round(m + x / 2 + k * (n + t / 2)) == u for k, u in zip(b, p))


def slopes(b, e):
    assert gcd(*b) == 1 and sum(e) == 0 and sum(k * u for k, u in zip(b, e)) == 1
    differences = [abs(i - j) for i, j in combinations(b, 2)]
    assert min(differences) > 1
    denom = {i: prod(i - j for j in b if j != i) for i in b}
    common = lcm(*denom.values())
    c = {i: common // v for i, v in denom.items()}
    assert all(c.values())
    assert all(sum(c[i] * i**a for i in b) == 0 for a in range(3))
    ds = lcm(6, *differences)
    for i, j, a, w in permutations(b):
        # §4.2 and §4.4, two spectator coordinates.
        xi = {k: Q(w - k, w - a) for k in b}
        zeta = {k: Q(k - a, w - a) for k in b}
        assert all(xi[k] + zeta[k] == 1 and a * xi[k] + w * zeta[k] == k for k in b)
        assert c[i] * xi[i] * zeta[i] == -c[j] * xi[j] * zeta[j] != 0
        # §5.5, integral shift indices after either division.
        assert Q(ds**2, i - w) % ds == 0
        assert Q(ds * (j - w), i - w).denominator == 1
    for x, t in product((Q(-2, 7), Q(0), Q(7, 3)), repeat=2):
        m = {k: c[k] * (x + k * t) for k in b}
        assert sum(m.values()) == sum(k * m[k] for k in b) == 0
        assert sum(m[k]**2 / c[k] for k in b) == 0
    polygon(b, e)


def bands():
    # (4.15) through (4.17), retaining the terminal band P+1.
    for size in range(1, 18):
        ix = range(1, size + 2)
        weights = {p: Q(sum(p <= j for j in range(1, size + 1)), size) for p in ix}
        assert weights[size + 1] == 0
        for p, q in product(ix, repeat=2):
            h = q - p
            assert weights[q] - weights[p] == Q(p - q, size) == Q(-h, size)


def exponents():
    # §5.1, finite Fourier support and the two spatial exponent pairs.
    indices = range(-6, 7)
    multiplicity = Counter((a + b, a**2 + b**2) for a, b in product(indices, repeat=2))
    assert max(multiplicity.values()) == 2
    assert sum(n**2 for n in multiplicity.values()) == 2 * len(indices)**2 - len(indices)
    for q in (Q(201, 100), Q(9, 4), Q(5, 2), Q(299, 100)):
        p = 2 + 2 * (q - 2)
        other = 2 * p / (p - 2)
        assert 2 / p + 2 / other == 1
        assert 11 * (1 - 2 / p) == 11 * (q - 2) / (q - 1)
    # §5.5, exponents of delta in the three terms of the mass estimate.
    a = Q(1, 1040)
    k = 2 * a
    assert min(k - a, a / 2, Q(1, 10) - 4 * a - 24 * k) == Q(1, 2080)
    assert 4 + 4 * 6 + 1 == 29  # L from J_0^4 K_1^4 L


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    b = example()
    for signs in product((-1, 1), repeat=3):
        signed = (0,) + tuple(k * s for k, s in zip(b[1:], signs))
        u, v, w = signs
        slopes(signed, (-u - v + w, u, v, -w))
    bands()
    exponents()
    print("0292 OK: 8 sign choices, 192 orderings, 8 polygons, 17 band lengths, exact exponents")

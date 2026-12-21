"""Exact finite arithmetic for the role sets in appendix A of 0291."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path
import re


def table():
    base = Path(__file__).resolve().parents[2]
    tables = []
    for folder in ("original/0291/build", "translated/0291"):
        source = (base / folder / "sections/07-lower-length.tex").read_text(encoding="utf-8")
        rows = re.findall(r"\\\{([0-4,]+)\\\}((?:&-?\d+){4})", source)
        assert len(rows) == 4
        tables.append({tuple(map(int, s.split(","))): tuple(map(int, c[1:].split("&")))
                       for s, c in rows})
    assert tables[0] == tables[1]
    assert set(tables[0]) == {(0,) + j for j in combinations(range(1, 5), 3)}
    return tables[0]


def moments(c):
    # (A.6-7) including every translation marking an adjacent pair.
    assert gcd(*c.values()) == 1
    assert all(v and 24 % v == 0 for v in c.values())
    assert len({v * prod(j - k for k in c if j != k) for j, v in c.items()}) == 1
    assert all(sum(j**d * v for j, v in c.items()) == 0 for d in range(3))
    for u, w in product([Q(-2, 5), Q(0), Q(7, 3)], repeat=2):
        m = {j: v * (u + j * w) for j, v in c.items()}
        assert sum(m.values()) == sum(j * m[j] for j in c) == 0
        assert sum(m[j]**2 / c[j] for j in c) == 0


def barycentric(c):
    checked = 0
    for i, j, a, b in permutations(c):
        xi = {k: Q(b - k, b - a) for k in c}
        zeta = {k: 1 - xi[k] for k in c}
        assert all(a * xi[k] + b * zeta[k] == k for k in c)
        assert c[i] * xi[i] * zeta[i] == -c[j] * xi[j] * zeta[j] != 0  # (A.9)
        # One-dimensional rational instances of (A.8), including nonzero carries.
        alpha = {i: 1, j: 0, a: -xi[i], b: -zeta[i]}
        assert sum(alpha.values()) == sum(k * alpha[k] for k in c) == 0
        for x, t in [(Q(7, 11), Q(-5, 4)), (Q(-2, 9), Q(1, 3))]:
            lam, theta, mat = Q(2, 7), Q(-3, 2), Q(5, 3)
            y = {k: x + k * t for k in c}
            d = {k: theta * y[k] % 1 for k in c}
            h = theta * t % 1
            carry = {k: d[k] - d[a] - (k - a) * h for k in c}
            assert all(v.denominator == 1 for v in carry.values())
            left = sum(alpha[k] * (lam * y[k]**2 + theta * y[k] * mat * d[k]) for k in c)
            right = sum(k**2 * alpha[k] for k in c) * (lam * t**2 + theta * t * mat * h)
            right += sum(alpha[k] * theta * y[k] * mat * carry[k] for k in c)
            assert left == right
        # Use b as the eliminated role in (A.11).
        assert Q(144, i - b) % 12 == 0
        assert Q(12 * (j - b), i - b).denominator == 1
        checked += 1
    return checked


def area(c):
    # Intersect all boundary lines; compute the convex hull area by shoelace.
    e = Q(1, 400)
    corners = set()
    for i, j in combinations(c, 2):
        for u, v in product([-e, e], repeat=2):
            t = (v - u) / (j - i)
            x = u - i * t
            if all(abs(x + k * t) <= e for k in c):
                corners.add((x, t))
    assert len(corners) == 4
    start, *rest = sorted(corners)
    opposite = (-start[0], -start[1])
    rest.remove(opposite)
    path = [start, rest[0], opposite, rest[1], start]
    twice = sum(u * t - v * s for (u, s), (v, t) in zip(path, path[1:]))
    assert abs(twice) / 2 == 4 * e**2 / (max(c) - min(c))  # (A.16)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    orderings = translations = 0
    for roles, weights in table().items():
        c = dict(zip(roles, weights))
        moments(c)
        area(c)
        orderings += barycentric(c)
        for shift in roles:
            if shift + 1 in roles:
                translated = {k - shift: v for k, v in c.items()}
                moments(translated)
                area(translated)
                assert barycentric(translated) == 24
                translations += 1
    print("0291 OK:", orderings, "orderings,", translations, "marked adjacent pairs")

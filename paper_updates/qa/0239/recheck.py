"""Finite checks for 239. Exact deletion-channel tests and a numerical mass check."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import atan, comb, exp, fsum, isclose, pi, prod
from pathlib import Path
import re


def check_source():
    base = Path(__file__).resolve().parents[2]
    for root in (base / "original/0239/build/manuscript", base / "translated/0239"):
        def source(name):
            return re.sub(r"\s+", "", (root / (name + ".tex")).read_text(encoding="utf-8"))

        assert r"m_{I\triangleJ}" in source("setup")
        assert r"2\mu_r(\RR^2)=1-\frac4\pi\arctan(e^{-\pi/r})" in source("multiscale")
        assert r"\left(\prod_{r=0}^{k-1}Z_r\right)G(u)=p^kF(Z)" in source("separation")
        assert (r"\binom{i_1-1}{l_1-1}\prod_{j=1}^{k-1}\binom{i_{j+1}-i_j-1}{l_{j+1}-l_j-1}"
                r"\,p^{l_k}q^{i_k-l_k}") in source("decoding")


def gaps(points):
    return tuple(b - a - 1 for a, b in zip((0,) + points, points))


def channel(ranks, inputs, p):
    pairs = tuple(zip(gaps(inputs), gaps(ranks)))
    if any(a < b for a, b in pairs):
        return 0
    return prod(comb(a, b) for a, b in pairs) * p**ranks[-1] * (1 - p)**(inputs[-1] - ranks[-1])


def monomial(bits, positions):
    return prod(bits[i - 1] for i in positions)


def power(params, indices, offset):
    return prod(a**(b + offset) for a, b in zip(params, gaps(indices)))


def trace(n, p):
    positions = range(1, n + 1)
    masks = [(mask, p**k * (1 - p)**(n - k)) for k in range(n + 1) for mask in combinations(positions, k)]
    assert sum(w for _, w in masks) == 1
    coefficients = moments = identities = 0
    for k in positions:
        tuples = list(combinations(positions, k))
        table = {}
        for ranks in tuples:
            row = {i: Q(0) for i in tuples}
            for mask, weight in masks:
                if len(mask) >= ranks[-1]:
                    row[tuple(mask[j - 1] for j in ranks)] += weight
            assert sum(row.values()) <= 1
            for inputs, value in row.items():
                assert value == channel(ranks, inputs, p)
                assert p.denominator**n % value.denominator == 0
                coefficients += 1
            table[ranks] = row
        for x in product((0, 1), repeat=n):
            values = {}
            traces = [(tuple(x[i - 1] for i in mask), weight) for mask, weight in masks]
            for ranks in tuples:
                values[ranks] = sum(w * monomial(y, ranks) for y, w in traces if len(y) >= ranks[-1])
                assert values[ranks] == sum(w * monomial(x, t) for t, w in table[ranks].items())
                moments += 1
            # Evaluate the generating identity on each point mass. Subtraction
            # and averaging are linear. Also test Z_0 = 0 before cancelling.
            for first in (Q(1, 3), -(1 - p) / p):
                u = (first,) + tuple(Q((-1)**j, j + 1) for j in range(1, k))
                z = tuple(1 - p + p * v for v in u)
                g = sum(values[t] * power(u, t, 0) for t in tuples)
                f = sum(monomial(x, t) * power(z, t, 1) for t in tuples)
                assert prod(z) * g == p**k * f
                assert g == p**k * sum(monomial(x, t) * power(z, t, 0) for t in tuples)
                identities += 1
    return coefficients, moments, identities


def sign_moments(r):
    # All subsets, including the empty set and r=0. Restricting to degree
    # at most D gives a principal submatrix of the same Gram matrix.
    subsets = [frozenset(c) for j in range(r + 1) for c in combinations(range(1, r + 1), j)]
    signs = list(product((-1, 1), repeat=r))
    mean = {s: Q(sum(monomial(y, s) for y in signs), len(signs)) for s in subsets}
    eps = Q(1, 8) / 8
    for y in signs:
        v = {s: monomial(y, s) for s in subsets}
        m = {s: (1 - eps) * v[s] + eps * mean[s] for s in subsets}
        for i, j in product(subsets, repeat=2):
            assert mean[i ^ j] == int(i == j)
            assert m[i ^ j] - eps * int(i == j) == (1 - eps) * v[i] * v[j]
    return len(signs) * len(subsets)**2


def mass():
    # Integrate the shifted Cauchy densities on [-r/2,r/2] by arctangent
    # differences and truncate the alternating tails symmetrically.
    for r in (0.5, 1, 1.5, 2):
        terms = 10000
        residual = fsum((-1 if j % 2 else 1) * (atan((j + .5) * r) - atan((j - .5) * r))
                        for j in range(-terms, terms + 1)) / pi
        rhs = 1 - 4 * atan(exp(-pi / r)) / pi
        assert isclose(1 - residual, rhs, abs_tol=2e-8, rel_tol=0)
        assert rhs > .737
        print("r", r, "twice mass", rhs, "difference", abs(1 - residual - rhs))


if __name__ == "__main__":
    check_source()
    tests = [trace(n, p) for n in range(2, 6) for p in (Q(1, 3), Q(1, 2), Q(3, 4))]
    print("coefficients, trace moments, generating identities", *map(sum, zip(*tests)))
    print("moment matrix entries", sum(sign_moments(r) for r in range(6)))
    mass()

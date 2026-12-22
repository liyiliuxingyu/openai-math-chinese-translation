"""Finite algebra checks for paper 0293. No claim of convergence verification."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from pathlib import Path
import re


def read_examples():
    root = Path(__file__).resolve().parents[2]
    for prefix in ("original/0293/build/paper", "translated/0293"):
        sections = root / prefix / "sections"
        transfer = (sections / "transfer.tex").read_text(encoding="utf-8")
        assert re.findall(r"\\\(e=(\d+/\d+)\\\)", transfer) == ["1/100"]
        assert r"\frac{4e^2}{3}" in transfer
        loc = (sections / "localization.tex").read_text(encoding="utf-8")
        assert r"\frac{p-q'}P" in loc
    return Q(1, 100)


def vdc():
    # Gaussian integers small enough for exact complex products.
    def norm(z):
        return int(z.real)**2 + int(z.imag)**2

    for n, h in product(range(1, 16), repeat=2):
        u = [complex(j % 5 - 2, j*j % 7 - 1) for j in range(1, n+1)]
        shifted = [sum(u[max(0, m-h):m]) for m in range(1, n+h)]
        assert sum(shifted) == h * sum(u)
        cross = sum((h-j) * (u[i+j]*u[i].conjugate()).real
                    for j in range(1, h) for i in range(n-j))
        rhs = h * sum(map(norm, u)) + 2 * cross
        assert sum(map(norm, shifted)) == rhs
        assert h**2 * norm(sum(u)) <= (n+h-1) * rhs


def moments():
    # Model the translated moments with an exact finite probability law.
    def det(a):
        return sum((-1)**sum(i > j for i, j in combinations(p, 2))
                   * prod(a[i][j] for i, j in enumerate(p)) for p in permutations(range(4)))

    z = [-2, 0, Q(1, 3), 4]
    v = [Q(-1, 2), Q(1, 2)]
    a = [[sum((x+y)**j for y in v)/2 for x in z] for j in range(4)]
    d = det(a)
    assert d == prod(y-x for x, y in combinations(z, 2)) != 0
    m = [Q(1), Q(3, 5), Q(9, 7), Q(-4, 3)]
    for scale in (1, 2, 5, 20, 200):
        rhs = [Q(0)] + [-m[j]/scale**j for j in range(1, 4)]
        beta = [det([[rhs[j] if i == k else a[j][i] for i in range(4)]
                     for j in range(4)]) / d for k in range(4)]
        for j in range(4):
            val = m[j] + sum(b * (scale*(x+y))**j/2 for x, b in zip(z, beta) for y in v)
            assert val == int(j == 0)
            assert (2**j-1) * val == 0


def transfer(e):
    # Expand the four first-order operators in §3, including the zero slope.
    c = [1]
    for j in range(4):
        c = [a-j*b for a, b in zip(c+[0], [0]+c)]
    assert c == [1, -6, 11, -6, 0]
    assert (2*3+2)*e < 1
    pts = set()
    for a, b in combinations(range(4), 2):
        for u, v in product([-e, e], repeat=2):
            t = (v-u)/(b-a)
            x = u-a*t
            if max(abs(x+j*t) for j in range(4)) <= e:
                pts.add((x, t))
    assert len(pts) == 4
    p = sorted(pts)
    p[2], p[3] = p[3], p[2]
    area = sum(x*v-y*u for (x, y), (u, v) in zip(p, p[1:]+p[:1]))
    assert abs(area)/2 == 4*e**2/3
    # w=4, lengths include zero, full block and a nontrivial tie.
    for root in (1, -1, 1j, -1j):
        w = [[0, 3+4j, -3+4j], [2, 2], [3j, 0, 3+7j], [1j, 0, 1j]]
        real = imag = 0
        peaks = []
        for b in w:
            delta = [root*(v-b[0]) for v in b]
            end = max(range(len(b)), key=lambda k: abs(delta[k]))
            d = delta[end]
            r = int(abs(d))
            assert r*r == d.real**2 + d.imag**2
            peaks.append(r)
            # Apply the conjugate phase using a common integer denominator.
            if r:
                for k in range(end):
                    z = d.conjugate()*(delta[k+1]-delta[k])
                    real += Q(int(z.real), 8*r)
                    imag += Q(int(z.imag), 8*r)
            sizes = [Q(int(k < end), 8) for k in range(len(b)-1)]
            assert max(sizes) + sum(abs(t-s) for s, t in zip(sizes, sizes[1:])) <= Q(1, 2)
        assert peaks == [5, 0, 5, 1]
        assert real == Q(sum(peaks), 8) and imag == 0


def rows():
    # Use sqrt(W)*F, so the normalized variation bound becomes 5W-4.
    for w in range(1, 9):
        raw = [(-1)**b * x for b in range(w) for x in (Q(1, 3), Q(2, 3), Q(2, 3))]
        for ix in [list(range(len(raw))), [0, 0, 0], sorted([0, 0, len(raw)-1, 2, 2, 1])]:
            edges = list(combinations_with_replacement(range(len(ix)), 2))
            for step in (1, 2, 7, 11):
                pairs = edges[::step]
                m = max((sum(r <= j < t for r, t in pairs)
                         for j in range(len(ix)-1)), default=0)
                assert sum((raw[ix[t]]-raw[ix[r]])**2 for r, t in pairs) <= (5*w-4)*m
    for d in range(1, 257):
        k = (d**5-1).bit_length()
        assert 2**k >= d**5 and 2**k < 2*d**5
        assert 16*(Q(d**5, 2**k) + Q((1+k)**2, 9)) <= Q(16, 9)*(9+(1+k)**2)
    for n in range(513):
        offset = 0
        for j in reversed(range(10)):
            if n & (1 << j):
                assert offset % (1 << j) == 0
                offset += 1 << j
        assert offset == n


def increments():
    for n in range(1, 26):
        f = [-3, 4, 0 if n % 2 else 7, 2]
        last = [0] * 4
        increments = []
        value = 0
        for t in range(n):
            j = t % 4
            fit = (t*t + 3*t) % 11 - 5
            inc = fit - last[j]
            for i, earlier in increments:
                if i != j:
                    value += earlier * inc * prod(f[a]-last[a] for a in range(4) if a not in (i, j))
            increments.append((j, inc))
            last[j] = fit
        rem = [x-y for x, y in zip(f, last)]
        terminal = prod(rem) + sum(g * prod(rem[:a]+rem[a+1:]) for a, g in enumerate(last))
        assert value + terminal == prod(f)


def bands_and_packing():
    for count in range(1, 32):
        # Index count+1 is the terminal band. It must appear in the sum.
        a = [(j*j % 5)-1 for j in range(1, count+2)]
        c = [(-1)**j*j for j in range(1, count+2)]

        def mean(x):
            return sum(Q(sum(x[:p]), count) for p in range(1, count+1))

        rhs = sum(Q(p-q, count) * x*y for p, x in enumerate(a, 1)
                  for q, y in enumerate(c, 1))
        assert sum(a)*mean(c) - mean(a)*sum(c) == rhs
    size = 256
    for spikes in ([0], [0, 4, 5, 6], [7, 64, 125], []):
        x = [int(j in spikes) for j in range(size)]
        y = x[::-1]

        def stop(l, r):
            if any(size*sum(z[l:r]) > 16*(r-l)*sum(z) for z in (x, y)):
                return r-l
            m = (l+r)//2
            return 0 if r-l == 1 else stop(l, m) + stop(m, r)

        assert 8*stop(0, size) <= size
    for n in range(1, 41):
        assert sum(Q(1, 4**k) for k in range(n)) == Q(4, 3)*(1-Q(1, 4**n))


if __name__ == "__main__":
    vdc()
    moments()
    transfer(read_examples())
    rows()
    increments()
    bands_and_packing()
    print("0293: finite identities, bounds, moments, geometry, phases, bands and packing OK")

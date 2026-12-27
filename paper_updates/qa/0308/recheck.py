"""Paper 308. Exact finite checks only. No general assertion is certified."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import re


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def sq(x, y):
    v = sub(x, y)
    return dot(v, v)


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for i, v_i in enumerate(v):
            if v_i:
                if i not in pivots:
                    pivots[i] = [x / v_i for x in v]
                    break
                v = [x - v_i * y for x, y in zip(v, pivots[i], strict=True)]
    return len(pivots)


def samples():
    """(2.4), (2.6)–(2.8) and (3.3). Squared distances avoid radicals."""
    vertices = edges = selected = 0
    for d in (3, 4, 5):
        cloud = [(0,) * d] + [tuple(int(i == j) for i in range(d)) for j in range(d)]
        cloud.extend([tuple(range(d)), (1,) * d])
        distances = {sq(x, y) for x, y in combinations(cloud, 2)}
        assert 0 not in distances
        for t in product((-1, 0, 1), repeat=d):
            values = [prod(Q(r - sq(x, t), r) for r in distances) for x in cloud]
            if t in cloud:
                assert values == [int(x == t) for x in cloud]
            common = sum(values) == 1 and all(
                all(a == b or s == 0 for a, b in zip(t, x, strict=True))
                for x, s in zip(cloud, values, strict=True)
            )
            assert common == (t in cloud)
            vertices += 1

        # A rotation in the first two coordinates. Omit antipodal displacements
        # only in the neighbor-flat check, never in the graph edge count.
        def rot(x):
            return ((3*x[0] - 4*x[1])*Q(1, 5), (4*x[0] + 3*x[1])*Q(1, 5), *x[2:])

        target = list(map(rot, cloud))
        for step in (1, 2, 3):
            pairs = list(combinations(range(len(cloud)), 2))[::step]
            used = set(pairs)
            lengths = Counter(sq(cloud[i], cloud[j]) for i, j in pairs)
            count = 0
            for (i, j), (k, l) in combinations(product(range(len(cloud)), repeat=2), 2):
                if (i, k) not in used or (min(j, l), max(j, l)) not in used:
                    continue
                p, q = cloud[i], target[j]
                z, t = cloud[k], target[l]
                if sq(p, z) != sq(q, t):
                    continue
                count += 1
                u, w = sub(z, p), sub(t, q)
                a, b = tuple(x + y for x, y in zip(u, w, strict=True)), sub(u, w)
                assert dot(a, b) == 0
                if not any(a):
                    continue
                # Explicit skew solution Z a = b.
                mat = [[Q(x*v - y*r, dot(a, a)) for y, v in zip(b, a, strict=True)]
                       for x, r in zip(b, a, strict=True)]
                assert tuple(dot(row, a) for row in mat) == b
                v0 = tuple(Q(x + y, 2) for x, y in zip(p, q, strict=True))
                y0 = tuple(Q(r, 2) for r in sub(p, q))
                c = sub(y0, (dot(row, v0) for row in mat))
                assert -dot(c, v0) == -dot(v0, y0)
                for x, y in ((p, q), (z, t)):
                    assert all(dot(row, x) + dot(row, y) + 2*h == dx
                               for row, h, dx in zip(mat, c, sub(x, y), strict=True))
                selected += 1
            assert count == 2 * sum(i*i for i in lengths.values())
            assert count * (1 + len(distances)) >= 2 * len(pairs)**2
            edges += count
    return vertices, edges, selected


def profiles():
    """Read both copies of Fig. 2. Use B=2^10 and exp(s)=2^10."""
    root = Path(__file__).resolve().parents[2]
    paths = ["original/0308/build", "translated/0308"]
    checked = 0
    for path in paths:
        src = (root / path / "figures/scale-profile.tex").read_text("utf-8")
        cuts = [(Q(b), int(i)) for b, i in re.findall(r"(-?\.\d)/(\d)", src)]
        assert [i for _, i in cuts] == [1, 2, 3, 4]
        times = [b for b, _ in cuts]
        assert times == sorted(times) and sum(times) == 0 and sum(times[:2]) < 0
        degree = [2 ** int(10 + 10*b) for b in times]
        assert degree == [4, 64, 8192, 524288] and prod(degree) == 2**40
        rows = re.findall(r"\\draw\[profile\] \(([-.\d]+),(\d)\) -- \(([-.\d]+),\2\)", src)
        assert len(rows) == 5
        for j, (l, dim, r) in enumerate(rows):
            l, r = Q(l), Q(r)
            assert (l, r) == (([-1] + times)[j], (times + [1])[j])
            assert int(dim) == 4 - j
            for i in range(int(10*l), int(10*r)+1):
                t = 2**(10+i)
                assert prod(min(t, x) for x in degree) == prod(degree[:j])*t**int(dim)
                checked += 1
    return checked


def sylvester():
    """Section 6.3. Include common roots at infinity and a zero form."""
    checked = 0
    for length in range(1, 7):
        # Degree L monomials U^i V^(L-i). The rows are all degree L-1 shifts.
        for i, j in product(range(length+2), repeat=2):
            rows = [[int(t <= length and x == y+t) for x in range(2*length)]
                    for t in (i, j) for y in range(length)]
            if min(i, j) > length:
                assert rank(rows) == 0
            else:
                deg = length if max(i, j) > length else min(i, j) + length - max(i, j)
                assert rank(rows) == 2*length - deg
            checked += 1
    return checked


def rotation(t, x):
    a, b = 1-t*t, 2*t
    return ((a*x[0]+b*x[1])/(1+t*t), (a*x[1]-b*x[0])/(1+t*t))


def motion():
    """(7.6)–(7.9). Reversing spatial isometry about the third axis."""
    checked = 0
    for t in map(Q, (-2, -1, 0, 1, 2)):
        for h in ((0, 0, 0), (2, 1, -3), (-3, 5, 6)):
            # d = -(I+S_perp)^(-1) h_perp.
            d = (Q(t*h[1]-h[0], 2), -Q(t*h[0]+h[1], 2))
            assert sub(tuple(-x for x in d), rotation(t, d)) == h[:2]
            for x in product((-1, 0, 1), repeat=3):
                a, b = rotation(t, x)
                y = (a+h[0], b+h[1], h[2]-x[2])
                v = tuple(Q(r+s, 2) for r, s in zip(x, y, strict=True))
                z = tuple(Q(r, 2) for r in sub(x, y))
                assert v[2] == Q(h[2], 2)
                assert z[:2] == (d[0]-t*v[1], d[1]+t*v[0])
                for i, j in product(range(-1, 2), repeat=2):
                    tau = z[2] + j*v[0] - i*v[1]
                    c = (d[0]-v[2]*j, d[1]+v[2]*i, tau)
                    cross = (j*v[2]-t*v[1], t*v[0]-i*v[2], i*v[1]-j*v[0])
                    assert sub(z, c) == cross
                    assert dot((i, j, 0), (c[0]-d[0], c[1]-d[1], tau)) == 0
                    checked += 1
    return checked


def segre():
    """Appendix A. Truncate (A.24) as a univariate power series at integer classes."""
    def coeff(p, u):
        return sum(comb(p, i)*(-2)**(u-i) for i in range(u+1))

    count = 0
    for e in range(3, 15):
        for a, ell in product(range(4), repeat=2):
            x, y = 0, 0
            for h in range(e-1):
                # (1 + 2at)(1 + (a-ell)t) multiplied by the Segre series.
                current = comb(e, h)*a**h - (3*a-ell)*x - 2*a*(a-ell)*y
                c = [coeff(e-1-i, h-i) for i in range(h+1)]
                assert min(c) >= 0 and c[-1] == 1
                assert current == sum(v*ell**i*a**(h-i) for i, v in enumerate(c))
                y, x = x, current
                count += 1
    return count


def planar():
    """(B.3) and the distance-energy identity in Theorem B.12."""
    count = 0
    for size in (2, 3, 4):
        cloud = list(product(range(size), repeat=2))
        lengths = Counter(sq(p, q) for p in cloud for q in cloud if p != q)
        # Cayley lines are c(t) = intercept + t*slope.
        for scale in (Q(1, 7), Q(-2, 9)):
            lines = []
            for x, y in product(cloud, map(lambda q: rotation(scale, q), cloud)):
                row = (Q(x[0]-y[0], 2), Q(x[1]-y[1], 2),
                       Q(x[1]+y[1], 2), -Q(x[0]+y[0], 2))
                lines.append(row)
                for t in (Q(-1), Q(0), Q(3, 2)):
                    u, v = row[0]+row[2]*t, row[1]+row[3]*t
                    assert (1+t*t)*row[2] == t*(u-x[0]) - (v-x[1])
                    assert (1+t*t)*row[3] == t*(v-x[1]) + (u-x[0])
            assert len(set(lines)) == len(cloud)**2
            matched = {}
            for i, j in combinations(range(len(lines)), 2):
                h, k, a, b = sub(lines[i], lines[j])
                if a == b == 0 or h*b != k*a:
                    continue
                t = -h/a if a else -k/b
                u, v, c, d = lines[i]
                matched.setdefault((t, u+c*t, v+d*t), set()).update([i, j])
            assert sum(len(s)*(len(s)-1) for s in matched.values()) == sum(k*k for k in lengths.values())
            count += len(matched)
    return count


if __name__ == "__main__":
    print("separators, graph edges, local flats", samples())
    print("profile values", profiles())
    print("Sylvester matrices", sylvester())
    print("motion/point intersections", motion())
    print("Segre coefficients", segre())
    print("planar intersections with multiplicity at least two", planar())

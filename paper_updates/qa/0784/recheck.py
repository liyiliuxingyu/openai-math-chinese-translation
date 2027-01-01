"""Finite calculations for X. Only the stated matrix models and small cases are checked."""
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without -O")


def tr(a):
    return tuple(zip(*a, strict=True))


def matrix(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def unit(n):
    return matrix(n, lambda i, j: int(i == j))


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in tr(b)) for row in a)


def scale(k, m):
    return tuple(tuple(k*x for x in row) for row in m)


def add(a, b):
    return matrix(len(a), lambda i, j: a[i][j] + b[i][j])


def det(m):
    if not m:
        return 1
    return sum((-1)**i*x*det(tuple(row[:i]+row[i+1:] for row in m[1:]))
               for i, x in enumerate(m[0]) if x)


def rank(m):
    for size in range(len(m), 0, -1):
        for rows in combinations(m, size):
            for cols in combinations(range(len(m)), size):
                if det(tuple(tuple(row[j] for j in cols) for row in rows)):
                    return size
    return 0


def basic():
    # Quarter turn, with reflection across the first axis.
    r = ((0, -1), (1, 0))
    j = ((1, 0), (0, -1))
    assert mul(mul(j, r), j) == tr(r) == scale(-1, r)
    assert mul(mul(r, j), tr(r)) == scale(-1, j)
    assert mul(j, j) == unit(2) and det(j) == -1
    assert all((sign*1j)**2 == -1 for sign in (-1, 1))
    # Type A3, fundamental weight coordinates written additively.
    roots = ((2, -1, 0), (-1, 2, -1), (0, -1, 2))
    assert det(roots) == 4
    mu = tuple(x-y for x, y in zip((0, 2, 0), roots[1]))
    assert mu == (1, 0, 1)
    count = 0
    for x, y, z in product(range(7), repeat=3):
        value = lambda a, b, c: sum(s*t for s, t in zip(roots[1], (a, b, c))) % 7
        assert value(x, y, z) == value(z, y, x) == (2*y-x-z) % 7
        count += 1
    print("Sections 3-4: quarter-turn and order-two lifts; A3 root and diagram reversal:", count)


# An element of Z[sqrt(3)] is a pair of coefficients. The matrices below
# represent twice the rotation to keep every entry integral in this basis.
def quad_mul(x, y):
    a, b = x
    c, d = y
    return a*c+3*b*d, a*d+b*c


def quad_sum(entries):
    return tuple(map(sum, zip(*entries)))


def compose(a, b):
    return matrix(8, lambda i, j: quad_sum(
        quad_mul(a[i][k], b[k][j]) for k in range(8)))


def doubled_rotation(c):
    a, b = c
    angles = (a, b, a+b, a-b)

    def entry(i, j):
        if i//2 != j//2:
            return (0, 0)
        k = angles[i//2] % 3
        if i == j:
            return ((2, -1, -1)[k], 0)
        return (0, (0, 1, -1)[k]*(1 if i > j else -1))
    return matrix(8, entry)


def reflect(m, plane):
    # Conjugate by changing the sign of the second coordinate of the plane.
    j = 2*plane+1
    return matrix(8, lambda s, t: tuple(-x if (s == j) != (t == j) else x for x in m[s][t]))


def skew(m):
    # (R - R^t)/sqrt(3) for the input matrix m=2R.
    def entry(i, j):
        a, b = m[i][j]
        c, d = m[j][i]
        assert a == c and (b-d) % 2 == 0
        return (b-d)//2
    return matrix(8, entry)


def pfaffian(a):
    if not a:
        return 1
    return sum((-1)**(i+1)*a[0][i]*pfaffian(
        tuple(tuple(x for k, x in enumerate(row) if k not in (0, i))
              for j, row in enumerate(a) if j not in (0, i)))
        for i in range(1, len(a)) if a[0][i])


def spin():
    group = tuple(product(range(3), repeat=2))
    u = {g: doubled_rotation(g) for g in group}
    assert len(set(u.values())) == len(group) == 9
    for x, y in product(group, repeat=2):
        z = tuple((a+b) % 3 for a, b in zip(x, y))
        assert compose(u[x], u[y]) == matrix(8, lambda i, j: tuple(2*k for k in u[z][i][j]))
    for g in group:
        m = u[g]
        assert compose(tr(m), m) == matrix(8, lambda i, j: (4*int(i == j), 0))
        planes = [i for i in range(4) if m[2*i][2*i] == (2, 0)]
        assert len(planes) == (4 if g == (0, 0) else 1)
        for i in planes:
            # J R_c has determinant +1, including the case J=R_c.
            assert reflect(m, i) == m
            assert reflect(reflect(m, i), 0) == reflect(m, 0)
    x, y = u[1, 0], u[0, 1]
    for a, b, want in [(x, y, -54), (reflect(x, 0), reflect(y, 0), 54)]:
        assert pfaffian(skew(a)) == pfaffian(skew(b)) == 0
        m = add(skew(a), scale(2, skew(b)))
        assert m == scale(-1, tr(m))
        pf = pfaffian(m)
        assert pf*pf == det(m)
        # Degree four, hence restore (sqrt(3))^4.
        assert 9*pf == want
    assert [pow(7, i, 9) for i in (1, 2, 3)] == [7, 4, 1]
    inertia = {g for g in group if sum(g) % 3 == 0}
    frob = {g for g in group if sum(g) % 3 == 1}
    assert len(inertia) == len(frob) == 3 and {(1, 0), (0, 1)} <= frob
    print("Example 6.9: 81 products, 9 individual conjugacies, Pfaffians -54 and +54")
    print("7^i mod 9 for i=1,2,3: 7,4,1; degree-one coset:", sorted(frob))


def residues():
    # A model for two conjugate projections on Sym^2 of a plane.
    e = unit(3)
    p = matrix(3, lambda i, j: int(i == j == 0))
    q = matrix(3, lambda i, j: int(i == j == 2))
    j = ((0, 0, 1), (0, -1, 0), (1, 0, 0))
    assert mul(j, tr(j)) == e and det(j) == 1
    assert mul(mul(j, p), tr(j)) == q

    def mark(m):
        trace = sum(m[i][i] for i in range(3))
        return add(scale(F(2, 3)*trace, e), scale(-1, m))

    for i, k in product(range(3), repeat=2):
        x = matrix(3, lambda a, b: int((a, b) == (i, k)))
        assert mark(mark(x)) == x
    assert mark(e) == e
    assert det(mark(p)) == F(-4, 27)
    assert [rank(m) for m in (p, mark(p), q)] == [1, 3, 1]
    assert rank(add(add(scale(F(1, 3), e), scale(F(1, 3), e)), scale(F(-2, 3), e))) == 0
    print("Example 10.5: involution on 9 matrix units; ranks 1,3,1; determinant -4/27")


if __name__ == "__main__":
    basic()
    spin()
    residues()

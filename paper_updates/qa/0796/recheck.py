"""Exact small linear-algebra checks for XVI.D. No arithmetic or motivic oracle."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O")


def transpose(a):
    return tuple(zip(*a, strict=True))


def mul(a, b):
    cols = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in cols) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def scale(c, a):
    return tuple(tuple(c*x for x in r) for r in a)


def det(m):
    ((a, b), (c, d)) = m
    return a*d-b*c


def inv(m):
    ((a, b), (c, d)) = m
    return scale(F(1, det(m)), ((d, -b), (-c, a)))


def symmetric():
    # Basis z^2, zt, t^2. Differentiate z -> z+ht and take columns.
    e = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    n = ((0, 0, 0), (2, 0, 0), (0, 1, 0))
    square = mul(n, n)
    assert n[2][0] == 0 and square[2][0] == 2
    assert mul(n, square) == scale(0, e)

    def shift(h):
        return ((1, 0, 0), (2*h, 1, 0), (h*h, h, 1))

    for a, b in product((F(i, 3) for i in range(-6, 7)), repeat=2):
        assert mul(shift(a), shift(b)) == shift(a+b)
        assert shift(a) == add(add(e, scale(a, n)), scale(a*a/2, square))
    print("Sections 2, 10: Sym^2, N[3,1]=0, N^2[3,1]=2, N^3=0; 169 pairs of shifts")


def dimensions():
    # Greenberg--Wiles formula in the paper is an INPUT. Only d>=2 is tested.
    def count(source, target, fixed, hom):
        return sum(y > x for x in source for y in target) - fixed - hom

    n = 0
    for m in range(1, 8):
        for isogenous in (False, True):
            assert count((0, 1), (m, m+1), 2, m == 1 and isogenous) == (
                2 if m >= 2 else int(not isogenous))
            n += 1
        assert count((0,), (m, m+1), 1, 0) == 1
        n += 1
        if m >= 2:
            assert count((0, 1), (m,), 1, 0) == 1
            n += 1
        for eta_c, trivial in [(-1, False), (1, False), (1, True)]:
            value = count((0,), (m,), eta_c*(-1)**m == 1, m == 1 and trivial)
            assert value == int(eta_c == (-1)**(m-1)) - int(m == 1 and trivial)
            n += 1
    print("Section 2: finite-arrow table, d>=2, m=1..7,", n, "cases; no Mordell-Weil ranks")


def pairings():
    # J models the ordered pairing. row(p)x = x^t J p.
    j = ((0, 1), (-1, 0))

    def row(p):
        return transpose(mul(j, p))

    n = 0
    for x, y in product(range(-2, 3), repeat=2):
        p = ((x,), (y,))
        ((r, s),) = row(p)
        for u, v in product((-1, 0, 1), repeat=2):
            assert r*u+s*v == u*y-v*x
        # Unipotent extension after pushing out by p -> e(-,p).
        ext = ((1, 0, r), (0, 1, s), (0, 0, 1))
        dual = ((1, 0, 0), (0, 1, 0), (-r, -s, 1))
        assert mul(transpose(ext), dual) == ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        assert dual[2][:2] == scale(-1, row(p))[0]
        for a, b, c, d in product(range(-2, 3), repeat=4):
            f = ((a, b), (c, d))
            deg = det(f)
            if deg <= 0:
                continue
            assert mul(mul(transpose(f), j), f) == scale(deg, j)
            assert mul(row(p), inv(f)) == row(scale(F(1, deg), mul(f, p)))
            if a == d and b == c == 0:
                assert mul(f, p) == scale(a, p)
                assert mul(row(p), inv(f)) == row(scale(F(1, a), p))
            n += 1
    print("Section 3: positive column, evaluation row and negative dual row; transport:", n,
          "pairs of matrices and vectors")


def paths():
    p, q = ((1,), (0,)), ((0,), (1,))
    pq, qp = mul(p, transpose(q)), mul(q, transpose(p))
    z = add(pq, qp)
    assert det(pq) == det(qp) == 0 and det(z) == -1
    assert z[0][1]-z[1][0] == 0
    # Multiplicity example only. No test of Chow products.
    a, b = ((1, 1), (0, 1)), ((1, 0), (2, 1))
    v = ((2,), (-1,))
    assert mul(mul(b, a), v) == mul(b, mul(a, v)) != mul(mul(a, b), v)
    # Columns ordered as (X_b X_a, X_c). Repeated copies of (1,1)
    # do not separate the two paths, but the two different rows do.
    assert det(((1, 1), (1, 1))) == 0 and det(((1, 0), (1, 1))) == 1
    print("Sections 4, 6, 8: symmetric tensor rank 2, wedge 0; order X_b X_a; path ranks 1, 2")


def ranks():
    bounds = []
    for r in (1, 2, 3):
        # Given ab >= r, a,b positive. a>r cannot improve on a=r, b=1.
        minimum = min(a + (r+a-1)//a for a in range(1, r+1))
        assert minimum == r+1
        assert 2*minimum+2 == 4+2*r
        bounds.append(2*minimum+2)
    assert bounds == [6, 8, 10]
    print("Section 10: conditional minimum of 2(a+b)+2 with ab>=r, r=1,2,3:", *bounds)


if __name__ == "__main__":
    symmetric()
    dimensions()
    pairings()
    paths()
    ranks()

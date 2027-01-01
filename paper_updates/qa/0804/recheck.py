"""Finite root-system and polynomial checks for XXIV, independent of TeX."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt


def cartan(n):
    a = [[2 * int(i == j) for j in range(n)] for i in range(n)]
    for i, j in [(1, 3), (2, 4)] + [(k, k+1) for k in range(3, n)]:
        a[i-1][j-1] = a[j-1][i-1] = -1
    return a


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def pair(x, a, y):
    return dot([dot(row, x) for row in a], y)


def step(x, v, m):
    return tuple(t + s*m for t, s in zip(x, v, strict=True))


def roots(n):
    a = cartan(n)
    seen = set(basis(n))
    todo = list(seen)
    while todo:
        x = todo.pop()
        assert pair(x, a, x) == 2
        for i, e in enumerate(basis(n)):
            y = step(x, e, -dot(x, a[i]))
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return sorted(seen)


def highest(n, rs, expected, node, perpendicular):
    a = cartan(n)
    top = max(rs, key=sum)
    assert top == expected and sum(sum(x) == sum(top) for x in rs) == 1
    assert tuple(dot(r, top) for r in a) == basis(n)[node-1]
    assert sum(pair(top, a, x) == 0 for x in rs) == perpendicular
    print(f"E{n}: highest={top}, pairing node={node}, orthogonal roots={perpendicular}")
    return top


def rotation(delta):
    a = cartan(8)
    e = basis(8)[-1]

    def reflection(x, v):
        return step(x, v, -pair(x, a, v))

    def r(x):
        return reflection(reflection(x, e), delta)

    for x in (e, delta):
        y = r(x)
        z = r(y)
        assert y != x and r(z) == x and not any(step(step(x, y, 1), z, 1))
    assert sum(pair(x, a, delta) == pair(x, a, e) == 0 for x in roots(8)) == 72
    print("E8: s_0 s_8 on the plane satisfies t^2+t+1, perpendicular roots=72")


def project(rs):
    a = cartan(7)
    e = basis(7)

    def half(i, j):
        return tuple(Q(c, 2) for c in step(e[i-1], e[j-1], 1))

    b = [half(1, 6), half(3, 5), e[1], e[3]]
    gram = [[pair(x, a, y) for x in b] for y in b]
    assert [gram[i][i] for i in range(4)] == [1, 1, 2, 2]
    assert {gram[i][j] for i in range(4) for j in range(i)} == {0, -Q(1, 2), -1}
    assert [pair(e[-1], a, u) for u in b] == [-Q(1, 2), 0, 0, 0]

    def image(x):
        t = x[-1]
        c = (x[0]+x[5]-2*t, x[2]+x[4]-3*t, x[1]-t, x[3]-2*t)
        # Verify the proposed projection against all four inner products.
        assert [dot(row, c) for row in gram] == [pair(x, a, v) for v in b]
        return c

    assert image(e[-1]) == (-2, -3, -1, -2)
    lengths = Counter()
    for root in rs:
        v = image(root)
        assert min(v) >= 0 or max(v) <= 0
        norm = pair(v, gram, v)
        assert norm in (0, 1, 2) and (norm < 2 or not root[-1])
        lengths[int(norm)] += 1
    print(f"E7: 126 orthogonal projections, mixed signs=0, squared lengths={sorted(lengths.items())}")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for n, count, determinant in ((6, 72, 3), (7, 126, 2), (8, 240, 1)):
        assert len(roots(n)) == count and det(cartan(n)) == determinant
        print(f"E{n}: roots={count}, determinant={determinant}")
    ratio = Q(det(cartan(6))*2, det(cartan(7)))
    assert ratio == 3 and isqrt(int(ratio))**2 != ratio
    a = cartan(7)
    assert Q(det([r[:-1] for r in a[:-1]]), det(a)) == Q(3, 2)
    print("E6+A1 to E7: determinant ratio=3, nonsquare; omega_7 coefficient=3/2")
    highest(7, roots(7), (2, 2, 3, 4, 3, 2, 1), 1, 60)
    delta = highest(8, roots(8), (2, 3, 4, 6, 5, 4, 3, 2), 8, 126)
    rotation(delta)
    project(roots(7))
    n = len(roots(8)) + 8
    assert n == 248 and n**2-(n+1) == 61255
    assert [1-8*t*(1-t) for t in (0, Q(1, 2), 1)] == [1, -1, 1]
    print("E8 dimension=248, exponent=61255; Peirce values (0, 1/2, 1) -> (1, -1, 1)")


if __name__ == "__main__":
    main()

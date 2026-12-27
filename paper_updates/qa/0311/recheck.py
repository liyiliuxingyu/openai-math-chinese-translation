"""第 311 篇的有限实例。用整数多项式和有理数，不能验证一般情形或层论论证。"""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb

ONE = {0: 1}
Q = {1: 1}


def plus(*args):
    result = {}
    for p in args:
        for e, a in p.items():
            result[e] = result.get(e, 0) + a
    return {e: a for e, a in result.items() if a}


def mul(p, q):
    return plus(*({i + j: a * b} for i, a in p.items() for j, b in q.items()))


def inverse(x):
    return tuple(x.index(i) for i in range(len(x)))


def swap(x, t):
    i, j = t
    return tuple(j if a == i else i if a == j else a for a in x)


def recover(interval, length):
    """仅用覆盖关系，从四层的八条边恢复反射边。"""
    arrows = {(x, y) for x in interval for y in interval
              if length[y] == length[x] + 1 and below(x, y)}
    while True:
        new = set()
        for a in interval:
            for p, q in combinations([x for x in interval if (a, x) in arrows], 2):
                middle = [x for x in interval if (p, x) in arrows and (q, x) in arrows]
                for r, s in combinations(middle, 2):
                    new.update((a, c) for c in interval
                               if (r, c) in arrows and (s, c) in arrows)
        if new <= arrows:
            return arrows
        arrows |= new


@cache
def below(x, y):
    return all(i <= j for k in range(1, len(x))
               for i, j in zip(sorted(x[:k]), sorted(y[:k])))


def symmetric(n):
    group = list(permutations(range(n)))
    roots = list(combinations(range(n), 2))
    length = {x: sum(x[i] > x[j] for i, j in roots) for x in group}
    edges = {(x, swap(x, t)): t for x in group for t in roots if x.index(t[0]) < x.index(t[1])}
    assert all(below(x, y) for x, y in edges)
    index = {(x, y): tuple(z for z in group if below(x, z) and below(z, y))
             for x in group for y in group if below(x, y)}

    @cache
    def r_poly(x, y):
        if x == y:
            return ONE
        if not below(x, y):
            return {}
        values = []
        for i in range(n - 1):
            sx, sy = (swap(w, (i, i + 1)) for w in (x, y))
            if length[sy] < length[y]:
                if length[sx] < length[x]:
                    values.append(r_poly(sx, sy))
                else:
                    values.append(plus(mul({1: 1, 0: -1}, r_poly(x, sy)), mul(Q, r_poly(sx, sy))))
        assert values and all(a == values[0] for a in values)
        return values[0]

    @cache
    def p_poly(x, y):
        if x == y:
            return ONE
        d = length[y] - length[x]
        tail = plus(*(mul(r_poly(x, z), p_poly(z, y)) for z in index[x, y] if z != x))
        p = {i: -a for i, a in tail.items() if 2 * i < d}
        assert plus(p, tail) == {d - i: a for i, a in p.items()}
        return p

    def plane_length(w, plane):
        return sum(w.index(a) > w.index(b) for a, b in plane)

    for (x, y), t in edges.items():
        planes = {frozenset([t, s]) if not set(t) & set(s)
                  else frozenset(combinations(sorted(set(t) | set(s)), 2)) for s in roots if s != t}
        differences = [plane_length(y, h) - plane_length(x, h) - 1 for h in planes]
        assert all(d >= 0 and d % 2 == 0 for d in differences)
        assert sum(differences) == length[y] - length[x] - 1

    def paths(x, b, order):
        counts = {y: {} for y in index[x, b]}
        counts[x] = ONE
        for u, v in order:
            counts[v] = plus(counts[v], mul(Q, counts[u]))
        return counts[b]

    def normalized(w, b, root_q):
        return sum(c * root_q ** (2 * i - length[b] + length[w])
                   for i, c in p_poly(w, b).items())

    for (x, b), interval in index.items():
        d = length[b] - length[x]
        arrows = [(u, v) for u, v in edges if u in interval and v in interval]
        assert recover(interval, length) == set(arrows)
        assert r_poly(x, b) == r_poly(inverse(x), inverse(b))
        assert p_poly(x, b) == p_poly(inverse(x), inverse(b))
        order = sorted(arrows, key=edges.get)
        increasing = paths(x, b, order)
        assert increasing == paths(x, b, reversed(order))
        # q=z^2，将每条长 k 的路替换为 (z-z^{-1})^k。
        expansion = plus(*({k - 2 * i: c * comb(k, i) * (-1)**i for i in range(k + 1)}
                           for k, c in increasing.items()))
        assert expansion == {2 * i - d: a for i, a in r_poly(x, b).items()}
        schedule = sorted(arrows, key=lambda e: edges[inverse(e[0]), inverse(e[1])])
        for root in (Fraction(1, 2), Fraction(2, 3)):
            vec = {w: normalized(w, b, 1 / root) for w in interval}
            for u, v in schedule:
                vec[u] += (1 / root - root) * vec[v]
            assert all(vec[w] == normalized(w, b, root) for w in interval)
    identity = tuple(range(n))
    if n == 4:
        assert p_poly(identity, (2, 3, 0, 1)) == {0: 1, 1: 1}
    print(f"S{n}: {len(index)} intervals, {len(edges)} reflection edges, "
          f"{sum(p_poly(x, y) != ONE for x, y in index)} nonconstant polynomials")


def dihedral(m):
    """交替字按首字母取正负号；最长元只保留正下标。"""
    group = range(1 - m, m + 1)

    def le(i, j):
        return i == j or abs(i) < abs(j)

    def edge(i, j):
        return abs(i) < abs(j) and (j - i) % 2 == 1

    def label(i, j):
        return (i + j) % (2 * m)

    tests = 0
    for i in group:
        for j in group:
            if abs(i) >= abs(j):
                continue
            d = abs(j) - abs(i)
            assert sum(edge(i, a) and edge(a, j) for a in group) == (0 if d % 2 else d)
            if not edge(i, j):
                continue
            for a in (i, j):
                for b in group:
                    if edge(a, b):
                        if a == j:
                            prediction = j > 0
                        elif b > 0:
                            prediction = j > 0 and b > abs(j)
                        else:
                            prediction = j > 0 or abs(b) < abs(j)
                        assert (label(a, b) > label(i, j)) == prediction
            for c in group:
                if le(j, c):
                    for sign in (1, -1):
                        def h(a):
                            return sum(edge(a, b) and le(b, c) and sign * (label(a, b) - label(i, j)) > 0
                                       for b in group)
                        assert h(i) - h(j) == (d - 1) // 2
                        tests += 1
    # 第 4.1 节。两种起首字母的交替字包括有限群最长元的两种表示。
    def canonical(i):
        return m if i == -m else i

    for sign in (-1, 1):
        def left(i):
            if i == m:
                return -sign * (m - 1)
            return canonical(sign * (1 - sign * i))

        for n in range(2, m + 1):
            w = canonical(sign * n)
            p = sign * (n - 2)
            coeff = {i: {} for i in group}
            for i in group:
                if le(i, left(w)):
                    factor = ONE if abs(left(i)) > abs(i) else Q
                    for z in (i, left(i)):
                        coeff[z] = plus(coeff[z], factor)
            for i in group:
                assert coeff[i] == plus(ONE if le(i, w) else {}, Q if n > 2 and le(i, p) else {})
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    for size in (3, 4):
        symmetric(size)
    print("I2(2..12):", sum(dihedral(m) for m in range(2, 13)), "later-edge comparisons")

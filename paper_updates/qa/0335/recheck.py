"""第 335 篇的有限复算。不能据此验证无穷情形、超限递归或一般定理。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, floor


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def pairs(elements):
    if not elements:
        yield ()
        return
    a = elements & -elements
    rest = elements ^ a
    for i in range(1, elements.bit_length()):
        b = 1 << i
        if rest & b:
            for tail in pairs(rest ^ b):
                yield (a | b,) + tail


def covers(c):
    # 六元集划分为三个二元块，在每个块上取秩一均匀拟阵。
    E = (1 << 6) - 1
    ranks = [[sum(bool(X & pair) for pair in p) for X in range(E+1)] for p in pairs(E)]
    assert len(ranks) == 15
    for r in ranks:
        for X in range(E+1):
            assert r[X] == X.bit_count() - r[E] + r[E ^ X]
    for r, s in product(ranks, repeat=2):
        for P in range(E+1):
            C = E ^ P
            # 直接按限制的秩检查生成条件，按收缩的秩差检查独立性。
            left = [(a, b) for a in subsets(P) if r[a] == r[P]
                    for b in subsets(P ^ a) if s[b] == s[P]]
            right = [(i, j) for i in subsets(C) if r[i | P] - r[P] == i.bit_count()
                     for j in subsets(C) if i | j == C and s[j | P] - s[P] == j.bit_count()]
            c['partitions'] += 1
            for (a, b), (i, j) in product(left, right):
                u, v = a | (C ^ i), b | (C ^ j)
                assert u & v == 0 and r[u] == r[E] and s[v] == s[E]
                x, y = E ^ u, E ^ v
                assert r[x] == x.bit_count() and s[y] == y.bit_count() and x | y == E
                c['witnesses'] += 1
                c['mixed'] += int(P != 0 and C != 0)


def columns(c):
    # 取块指标 3，八个不同前缀给出八个二元列，遍历该块全部函数。
    table = tuple(product(range(2), repeat=8))
    for k in range(1, 9):
        for subset in combinations(range(8), k):
            counts = Counter(tuple(row[i] for i in subset) for row in table)
            assert len(counts) == 2**k and set(counts.values()) == {2**(8-k)}
            c['column_sets'] += 1
    for k in range(1, 5):
        for labels in product(range(2), repeat=k):
            avoid = sum(all(row[2*i] or row[2*i+1] != t for i, t in enumerate(labels)) for row in table)
            assert F(avoid, len(table)) == F(3, 4)**k
            c['avoidance'] += 1


def probe(ds, sizes, n):
    # 自此有限段之后，所有块上的差都取零。
    tail = [F(x, w) for x, w in zip(ds[n:], sizes[n:])] + [F(0)]
    return sum(ds[:n]) + sum(sizes[:n]) * (min(tail)+max(tail))


def probes(c):
    sizes = [2*2**(2**m) for m in range(4)]
    assert all(w >= 2*sum(sizes[:m]) for m, w in enumerate(sizes))
    for d in product(range(-2, 3), repeat=4):
        for n in range(1, 5):
            f = probe(d, sizes, n)
            assert f == -probe([-x for x in d], sizes, n)
            for m, w in enumerate(sizes):
                if d[m] == w//2:
                    continue
                other = list(d)
                other[m] += 1
                diff = probe(other, sizes, n) - f
                assert int(m < n) <= diff <= 1
                c['probe_steps'] += 1
    for a in {F(j, d) for d in range(1, 10) for j in range(-6*d, 6*d+1)}:
        if a <= -1:
            assert -1 < a+floor(-a) <= 0
            assert all(a+h <= -1 for h in range(floor(-a)))
        elif a > 0:
            assert -1 < a-ceil(a) <= 0
            assert all(a-h > 0 for h in range(ceil(a)))
        c['rounding'] += 1


def zones(c):
    # 四元集上的主超滤子和一个反单调的整数秩。只检验分区与单步递降。
    D = 15

    def large(a):
        return bool(a & 1)

    def rank(a):
        assert large(a)
        return (D ^ a).bit_count()

    def upper(l, r):
        y = D ^ r
        return large(l) and (not large(y) or rank(l) <= rank(y))

    for u, r in product(range(D+1), repeat=2):
        y = D ^ r
        low = upper(D ^ u, y)
        high = upper(u, r)
        ok = (large(u) and large(y) and rank(u) > rank(y) or
              large(D ^ u) and large(r) and rank(D ^ u) > rank(r))
        assert sum((low, high, ok)) == 1
        c['states'] += 1
        if high:
            for a, b in product(subsets(D ^ u), subsets(D ^ r)):
                assert upper(u | a, r | b)
                c['inclusions'] += 1
        if ok and large(u):
            for x, z in product(subsets(u), subsets(r)):
                if large(x):
                    assert large(D ^ z)
                    assert rank(x) >= rank(u) > rank(y) >= rank(D ^ z)
                    c['descents'] += 1


if __name__ == '__main__':
    c = Counter()
    covers(c)
    columns(c)
    probes(c)
    zones(c)
    assert c['partitions'] == 14400 and c['states'] == 256
    print(dict(sorted(c.items())))

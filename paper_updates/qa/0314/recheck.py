"""第 314 篇的有限实例校核。用整数和分数独立计算，不检验渐近定理。"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, prod


def points(q, n):
    """取首个非零坐标为 1 的代表元。"""
    return [(0,) * i + (1,) + rest for i in range(n)
            for rest in product(range(q), repeat=n-i-1)]


def planes(q, j):
    pts = points(q, j+1)
    return [{i for i, x in enumerate(pts) if sum(a*b for a, b in zip(x, y)) % q == 0}
            for y in pts]


def incidence():
    """第 2、3 节。逐对数超平面，再核含正负权的方差及过中心的线束。"""
    counts = Counter()
    for q, j in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (5, 2)):
        Q = [(q**(i+1)-1)//(q-1) for i in range(j+1)]
        rows = planes(q, j)
        size = len(rows)
        assert size == Q[j] and set(map(len, rows)) == {Q[j-1]}
        for a, b in combinations(rows, 2):
            assert len(a & b) == Q[j-2]
            counts["pairs"] += 1
        weights = [(v*v + 3*v + 2) % 17 - 8 for v in range(size)]
        total = sum(weights)
        mu = F(total * Q[j-1], size)
        lhs = sum((sum(weights[x] for x in row)-mu)**2 for row in rows)
        rhs = q**(j-1)*(sum(x*x for x in weights) - F(total**2, size))
        assert lhs == rhs
        if j == 3:
            for x in range(size):
                lines = {frozenset((a & b)-{x})
                         for a, b in combinations([h for h in rows if x in h], 2)}
                assert len(lines) == Q[2] and {len(l) for l in lines} == {q}
                assert set().union(*lines) == set(range(size))-{x}
                counts["centers"] += 1
        counts["spaces"] += 1
    return dict(counts)


def flags():
    """第 2 节。允许重复，在七点平面遍历全部长度为三的流。"""
    rows = planes(2, 2)
    choices = [(a, b) for b, row in enumerate(rows) for a in row]
    assert len(choices) == 21

    def edges(stream):
        return {(i, j) for i, j in combinations(range(3), 2)
                if stream[i][0] in rows[stream[j][1]]
                and stream[j][0] not in rows[stream[i][1]]}

    result = Counter()
    for s in product(choices, repeat=3):
        graph = edges(s)
        rev = tuple((b, a) for a, b in reversed(s))
        assert edges(rev) == {(2-j, 2-i) for i, j in graph}
        assert len(graph) < 3
        result[len(graph)] += 1
    assert sum(result.values()) == 21**3
    return dict(sorted(result.items()))


def pair_moments():
    """第 4 节。用独立区域的空与非空两种结果枚举，再与并集公式比较。"""
    q = 3
    rows = planes(q, 3)
    support = set(range(32))
    # 选取一个单元，令每点单批为空的概率为 (9/10)^q。
    # 这相当于 L = -n' log(9/10)，使所有待核的概率都为有理数。
    unit = F(9, 10)
    zero = unit**q
    result = Counter()
    for x in (0, 5, 35):
        own = {0} if x != 35 else set()
        X = support - own - {x}
        b = unit**(len(support)-len(own))
        hits = [h & X for h in rows if x in h]
        for h, k in product(hits, repeat=2):
            probs = [zero**len(e) for e in (h-k, k-h, h & k)]
            m1 = m2 = m12 = mass = 0
            for a, c, t in product((0, 1), repeat=3):
                weight = prod(p if e else 1-p for p, e in zip(probs, (a, c, t)))
                # a、c、t 是三个互不相交区域的空集示性函数。
                y, z = a*t-b, c*t-b
                m1 += y*weight
                m2 += z*weight
                m12 += y*z*weight
                mass += weight
            assert mass == 1
            assert (m1, m2) == (zero**len(h)-b, zero**len(k)-b)
            covariance = zero**(len(h)+len(k)) * (zero**(-len(h & k))-1)
            assert m12 == m1*m2 + covariance
            result["pairs"] += 1
            result["overlap"] += bool(h & k)
            result["diagonal"] += h == k
    return dict(result)


def representatives():
    """第 5 节。将熵乘以样本数再取指数，全程用有理数核对总相关恒等式。"""
    law = [(x, y, (x+y) % 3, (x*y) % 5, y % 2, int(x < y))
           for x in range(4) for y in range(6) for _ in range(1+(x == y))]
    n = len(law)
    all_slots = tuple(range(6))

    def entropy(slots):
        counts = Counter(tuple(row[i] for i in slots) for row in law)
        return F(n**n, prod(c**c for c in counts.values()))

    def tc(slots, given=()):
        den = entropy(given)
        return prod(entropy(given+(i,))/den for i in slots) / (entropy(given+slots)/den)

    checks = 0
    for k in range(1, 6):
        for sel in combinations(all_slots, k):
            rest = tuple(i for i in all_slots if i not in sel)
            drop = tc(all_slots) / tc(rest, sel)
            factors = [entropy((i,))*entropy(sel)/entropy(sel+(i,)) for i in rest]
            assert all(f >= 1 for f in factors)
            assert drop == tc(sel)*prod(factors) >= 1
            checks += 1
    return checks


def evaluation():
    """第 6 节。在 F_3 的射影平面上逐一核对线性多项式的消失传递。"""
    pts = points(3, 3)
    rows = planes(3, 2)
    assert len(pts) == 13
    lines = [sum(1 << x for x in h) for h in rows]
    count = nonempty = 0
    # 射影直线上两个不同的点已足以确定齐次一次式在该线上的限制。
    for mask in range(1, 1 << len(pts)):
        union = 0
        for line in lines:
            if (mask & line).bit_count() >= 2:
                union |= line
        for vanished in lines:
            if mask & ~vanished == 0:
                assert not (union & ~vanished)
                count += 1
                nonempty += bool(union)
    assert (count, nonempty) == (13*(2**4-1), 13*(2**4-1-4))
    return (2**len(pts)-1, count, nonempty)


def binomials():
    """第 7 节。对照中心二项式系数、完整素数幂的贡献以及均值下界。"""
    primes = [p for p in range(2, 1025) if all(p % i for i in range(2, isqrt(p)+1))]
    checked = 0
    for m in range(1, 513):
        central = comb(2*m, m)
        assert central*(2*m+1) >= 4**m >= central
        full = reconstructed = 1
        for p in primes:
            if p > 2*m:
                break
            power = p
            while power <= 2*m:
                exponent = (2*m)//power - 2*(m//power)
                assert exponent in (0, 1)
                reconstructed *= p**exponent
                full *= p
                power *= p
            if m < p:
                assert central % p == 0
        assert central == reconstructed and full % central == 0
        checked += 1
    return checked


def independent_sets():
    """第 7 节。条件化在闭邻域之外，按实际独立集列表验算两种统计量。"""
    counts = Counter()
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for flag in range(1 << len(edges)):
            adj = [0]*n
            for bit, (u, v) in enumerate(edges):
                if flag & (1 << bit):
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            if any(adj[u] & adj[v] for u, v in edges if adj[u] & (1 << v)):
                continue
            counts["graphs"] += 1
            sets = [s for s in range(1 << n)
                    if all(not (s & a) for i, a in enumerate(adj) if s & (1 << i))]
            for x, row in enumerate(adj):
                groups = defaultdict(list)
                for s in sets:
                    groups[s & ~(row | (1 << x))].append(s)
                for outside, group in groups.items():
                    z = sum(not (outside & a) for i, a in enumerate(adj) if row & (1 << i))
                    assert len(group) == 1 + 2**z
                    assert sum((s >> x) & 1 for s in group) == 1
                    degree = sum((s & row).bit_count() for s in group)
                    assert 2*degree == z*2**z
                    assert 4*degree >= z*len(group)
                    counts["groups"] += 1
                    counts["zero"] += z == 0
    return dict(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("须启用断言")
    for test in (incidence, flags, pair_moments, representatives, evaluation,
                 binomials, independent_sets):
        print(test.__name__, test())

"""第 322 篇中的覆盖计数、带符号恒等式和耦合。仅复算有限例子。"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod, comb
from functools import reduce
from operator import or_


def uniform():
    # 三点上的二元边族。以小阈值代替超大元组长度，穷举所有抽样结果。
    edges = (3, 5, 6)
    cases = tests = ab = 0
    for family_mask in range(8):
        family = [e for i, e in enumerate(edges) if family_mask >> i & 1]
        for rho in (Q(1, 3), Q(2, 3)):
            d = {I: sum(e & I == I for e in family)*rho**(2-I.bit_count())
                 for I in range(7)}
            assert sum(v*rho**I.bit_count() for I, v in d.items()) == 4*len(family)*rho**2
            for T in (Q(1), Q(2)):
                direct = {I for I in d if d[I] > T}
                regular = [e for e in family if all(e & I != I for I in direct)]
                for B in range(8):
                    v = sum(rho**(e & ~B).bit_count() for e in regular)
                    assert v <= T*sum(comb(B.bit_count(), j) for j in range(3))
                    tests += 1
                for m in (2, 3):
                    pairs = list(product(regular, repeat=2))
                    tuples = list(combinations(regular, m))
                    counts = Counter()
                    pi = Q(1, 4)
                    for mask in range(1 << len(pairs)):
                        chosen = {v for j, v in enumerate(pairs) if mask >> j & 1}
                        weight = pi**len(chosen)*(1-pi)**(len(pairs)-len(chosen))
                        G = direct | {u | v for u, v in chosen}
                        for row in tuples:
                            if chosen.isdisjoint(product(row, repeat=2)):
                                G.add(reduce(or_, row, 0))
                                counts[row] += weight
                        for S in range(8):
                            if sum(e & S == e for e in family) >= m:
                                assert any(I & S == I for I in G)
                        cases += 1
                    for row in tuples:
                        assert counts[row] == (1-pi)**(m*m)
                        ab += 1
    return tests, cases, ab


def constants():
    checked = 0
    for h in (64, 65, 128, 256):
        m = 2**(12*h)
        for r in range(1, h+1):
            assert 1+r*m <= (h+1)*m <= 2**(13*h)
            assert 4*h+13*r*h+1 <= 18*h*h <= 18*2**(2*h) <= 2**(4*h) == m//2**(8*h)
            checked += 1
    # 先按 h 后按 r 计算两重几何级数。
    for exponent, factor, value in ((1, 3, Q(6, 2**64-1)), (4, 1, Q(16, 15*(2**256-1)))):
        x = Q(1, 2**exponent)
        assert factor*x**64/(1-x)/(1-x**64) == value
    assert Q(1, 64)+Q(6, 2**64-1) < Q(1, 2)
    assert Q(16, 15*(2**256-1)) < Q(1, 2**32)
    return checked


def signed():
    # 用分母的幂清掉各坐标归一化的平方根。
    cases = exceptional = dense = 0
    for q in (Q(1, 4), Q(1, 2), Q(2, 3)):
        mu = [q**x.bit_count()*(1-q)**(3-x.bit_count()) for x in range(8)]
        for code in range(256):
            F = [x for x in range(8) if code >> x & 1]
            mass = sum(mu[x] for x in F)
            b, sq = [], []
            for U in range(8):
                k = U.bit_count()
                # 按定义对补坐标求平均，再对 U 的取值作交替求和。
                b.append((1-q)**k*sum((-1)**(x & U).bit_count()
                         *q**(x & ~U).bit_count()*(1-q)**(3-k-(x & ~U).bit_count()) for x in F))
                raw = sum(mu[x]*prod(q-(x >> j & 1) for j in range(3) if U >> j & 1) for x in F)
                sq.append(raw**2/(q*(1-q))**k)
                assert sq[U] == (q/(1-q))**k*b[U]**2
            assert b[0] == mass == sum(sq)
            assert sum(q**i.bit_count()*b[i]**2 for i in range(8)) <= mass
            # 32 行的并所能包含的坐标，在三元底集上可直接由全部成员的并判定。
            union = 0
            for x in F:
                union |= x
            for S in range(8):
                if F and (S & union) == S:
                    continue
                subset = [i for i in range(8) if i & S == i]
                assert sum((-1)**i.bit_count()*b[i]**32 for i in subset) == 0
                if mass >= Q(1, 2):
                    assert sum(b[i]**32 for i in subset if i) >= Q(1, 2**32)
                    dense += 1
                exceptional += 1
            cases += 1
    return cases, exceptional, dense


def signed_columns():
    # 另以两行、两个坐标直接求带符号列乘积，不使用 32 行例的支集判据。
    total = 0
    for q in (Q(1, 4), Q(1, 2), Q(2, 3)):
        mu = [q**x.bit_count()*(1-q)**(2-x.bit_count()) for x in range(4)]
        R = [v-(1-q)**2*(-1)**k.bit_count() for k, v in enumerate(mu)]
        assert R[0] == 0
        for code in range(16):
            F = [x for x in range(4) if code >> x & 1]
            b = [(1-q)**U.bit_count()*sum((-1)**(x & U).bit_count()
                 *q**(x & ~U).bit_count()*(1-q)**(2-U.bit_count()-(x & ~U).bit_count())
                 for x in F) for U in range(4)]
            for S in range(4):
                lhs = sum(prod((R if S >> j & 1 else mu)[(x >> j & 1)+2*(y >> j & 1)]
                               for j in range(2)) for x, y in product(F, repeat=2))
                rhs = sum((-1)**i.bit_count()*b[i]**2 for i in range(4) if i & S == i)
                assert lhs == rhs
                if all((x | y) & S != S for x, y in product(F, repeat=2)):
                    assert lhs == 0
                total += 1
    return total


def coupling():
    outcomes = 0
    for p in (Q(1, 6), Q(1, 3), Q(1, 2), Q(3, 4)):
        columns = Counter()
        if 3*p < 1:
            columns[0] = 1-3*p
            for j in range(3):
                columns[1 << j] = p
        else:
            t = (3*p-1)/2
            assert 0 <= t < 1
            for j in range(3):
                for mask in range(8):
                    if mask >> j & 1:
                        k = mask.bit_count()-1
                        columns[mask] += t**k*(1-t)**(2-k)/3
        assert sum(columns.values()) == 1
        rows = [Counter() for _ in range(3)]
        union = Counter()
        for bits in product(columns, repeat=3):
            mass = prod(columns[b] for b in bits)
            masks = [sum(1 << i for i, b in enumerate(bits) if b >> j & 1) for j in range(3)]
            for row, mask in zip(rows, masks):
                row[mask] += mass
            union[masks[0] | masks[1] | masks[2]] += mass
            outcomes += mass > 0
        q = min(3*p, 1)
        for mask in range(8):
            k = mask.bit_count()
            assert all(row[mask] == p**k*(1-p)**(3-k) for row in rows)
            assert union[mask] == q**k*(1-q)**(3-k)
    return outcomes


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请勿以 -O 或 -OO 运行此脚本")
    print("extensions, pair sampling, survival", uniform())
    print("scalar bounds", constants())
    print("signed 32", signed())
    print("two-row expansion", signed_columns())
    print("couplings", coupling())

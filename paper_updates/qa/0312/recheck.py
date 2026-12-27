"""第 312 篇的有限算例。独立计数，不实现墙历程的逐词分配，不据此推断一般情形。"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def partitions(n, bound):
    if n == 0:
        yield ()
    for i in range(min(n, bound), 0, -1):
        for tail in partitions(n - i, i):
            yield (i,) + tail


def elementary_data(n):
    """在 n 个变量中直接乘各个初等多项式，以共轭分拆对应的单项式为首项。"""
    data = []
    for shape in partitions(n, n):
        lead = tuple(sum(i > j for i in shape) for j in range(n))
        poly = Counter()
        for choices in product(*(combinations(range(n), i) for i in shape)):
            exp = tuple(sum(j in s for s in choices) for j in range(n))
            poly[exp] += 1
        assert max(poly) == lead and poly[lead] == 1
        words = set(permutations(j for j, m in enumerate(shape) for _ in range(m)))
        ascents = Counter(mask(w, set()) for w in words)
        data.append((lead, shape, poly, ascents))
    return sorted(data, reverse=True)


def mask(w, edges):
    return sum(1 << i for i, (a, b) in enumerate(zip(w, w[1:]))
               if a < b and (a, b) not in edges)


def colorings(n, edges, data):
    """从全部正常着色计算系数，三角消元后逐项确认余式为零。"""
    x, y = Counter(), Counter()
    for f in product(range(n), repeat=n):
        if any(f[i] == f[j] for i, j in edges):
            continue
        asc = sum(f[i] < f[j] for i, j in edges)
        exp = tuple(f.count(j) for j in range(n))
        x[exp, asc] += 1
        y[exp, len(edges) - asc] += 1
    assert x == y
    total = x.total()
    coeff = {}
    for lead, shape, poly, _ in data:
        c = tuple(x[lead, d] for d in range(len(edges) + 1))
        assert min(c) >= 0 and c == c[::-1]
        coeff[shape] = c
        for d, v in enumerate(c):
            for exp, m in poly.items():
                x[exp, d] -= m * v
    assert not any(x.values())
    return total, coeff


def required(counts, n):
    """汇总必含掩码，保留能量分次。"""
    table = counts.copy()
    for bit in range(n - 1):
        for (j, e), c in list(table.items()):
            if j & (1 << bit):
                table[j ^ (1 << bit), e] += c
    return table


def graphs():
    stats = Counter()
    for n in range(6):
        data = elementary_data(n)
        for h in product(*(range(i, n) for i in range(n))):
            if tuple(sorted(h)) != h:
                continue
            edges = {(i, j) for i in range(n) for j in range(i + 1, h[i] + 1)}
            m = len(edges)
            nc, coeff = colorings(n, edges, data)
            stats.update(graphs=1, proper=nc, shapes=len(coeff))
            if h == (1, 2, 2):
                assert coeff == {(3,): (1, 1, 1), (2, 1): (0, 1, 0), (1, 1, 1): (0, 0, 0)}
            if n == 2:
                assert coeff[(2,)] == ((1, 1) if m else (0,))
                assert coeff[(1, 1)] == ((0, 0) if m else (1,))
            exact, target, digits = Counter(), Counter(), Counter()
            for w in permutations(range(n)):
                j = mask(w, edges)
                digits_w = tuple(sum(w.index(b) < w.index(a) for a in range(b)
                                     if (a, b) in edges) for b in range(n))
                inv = sum(digits_w)
                # 直接在量子环面累加按词序出现的每一对字母的配对。
                energy = sum((1 if a > b else -1)
                             for a, b in combinations(w, 2) if (min(a, b), max(a, b)) in edges)
                assert energy == 2 * inv - m and -m <= energy <= m
                exact[j, energy] += 1
                s = w[::-1]
                assert (j == 0) == all(a < b or (b, a) in edges for a, b in zip(s, s[1:]))
                assert sum(s.index(a) > s.index(b) for a, b in edges) == m - inv
                if not j:
                    digits[digits_w] += 1
            bounds = [range(1 + sum((a, b) in edges for a in range(b))) for b in range(n)]
            assert digits == Counter(product(*bounds))
            # 用着色消元的形状系数作独立计数，检验式 (6.13) 两侧相应的基数条件。
            for _, shape, _, ascents in data:
                for j, words in ascents.items():
                    for d, count in enumerate(coeff[shape]):
                        if count:
                            target[j, 2 * d - m] += count * words
            assert exact == target
            # 从包边界重建有序分拆，独立计算 [z^shape] e_{k(J)}，不对目标词做子集求和。
            by_packets = Counter()
            for j in range(1 << max(n - 1, 0)):
                cuts = [0] + [i for i in range(1, n) if not j & (1 << (i-1))] + [n]
                sizes = tuple(sorted((b-a for a, b in zip(cuts, cuts[1:]) if a < b), reverse=True))
                poly = next(p for _, s, p, _ in data if s == sizes)
                for shape, c in coeff.items():
                    multiplicity = poly[shape + (0,) * (n-len(shape))]
                    for d, v in enumerate(c):
                        if multiplicity and v:
                            by_packets[j, 2*d - m] += multiplicity * v
            assert required(exact, n) == by_packets
            stats.update(words=exact.total(), admissible=digits.total(), masks=1 << max(n - 1, 0))
    assert stats["graphs"] == 65
    print("n=0..5", dict(stats))


def units():
    """取 Ω(a,b)=1 的两射线例子，比较 D_a D_b 与 D_b D_(a+b) D_a 的有理数系数。"""
    tests = 0
    for v in map(Fraction, [2, 3]):
        u = [v**(-j*j) / prod(1 - v**(-2*i) for i in range(1, j + 1)) for j in range(6)]
        for m in range(6):
            for n in range(6 - m):
                rhs = sum(u[n-k] * u[k] * u[m-k] *
                          v**(-(n-k)*k - (n-k)*(m-k) - k*(m-k)) for k in range(min(m, n) + 1))
                assert u[m] * u[n] * v**(m*n) == rhs
                tests += 1
    # 正、负穿墙时的有限乘积经中心化后与标量字母的初等多项式比较。
    for t in range(-8, 9):
        a = abs(t)
        factors = range(1, t + 1) if t > 0 else range(t + 1, 1)
        actual = Counter({(0, 0): 1})
        for i in factors:
            actual.update({(j+1, d-1+2*i): c for (j, d), c in actual.items()})
        centered = Counter({(j, d-j*t): c for (j, d), c in actual.items()})
        letters = range(1-a, a, 2)
        expected = Counter((j, sum(S)) for j in range(a+1) for S in combinations(letters, j))
        assert centered == expected
    print("two rays", tests, "centered crossings", 17)


def triangle():
    """按整数放大后的时刻构图，从交错型直接求配对，对照式 (5.16)–(5.18)。"""
    count, fixed, mixed = 0, 0, 0
    for D in range(2, 5):
        bridges = [(j, i) for j in range(D-1, 0, -1) for i in range(j, D)]
        step = len(bridges) + 1
        time = {i: i*step for i in range(1, D+1)}
        time.update({b: b[1]*step+r for r, b in enumerate(bridges, 1)})
        for values in product(range(3), repeat=len(bridges)):
            u = Counter(dict(zip(bridges, values)))
            m = Counter({1: 1})
            gaps = []
            for i in range(1, D):
                row = [i] + [(j, i) for j in range(i, 0, -1)] + [i+1]
                for a, b in zip(row, row[1:]):
                    c = u[1, i] if a == i else u[a]
                    m[a] -= c
                    m[b] += c
                    if c:
                        gaps.append((a, b))
                assert sum(m[j, i] for j in range(1, i+1)) == 0
            assert sum(m.values()) == 1
            pairing = {x: sum(c * (1 if time[x] > time[y] else -1)
                              for y, c in m.items() if 0 < abs(time[x] - time[y]) < step) for x in time}
            xi = {(j, i): pairing[j, i] - pairing[i] for j, i in bridges}
            T = {(j, i): u[j, i] - u[j+1, i+1] for j, i in bridges}
            for j, i in bridges:
                right = (i == 1) - u[j, i] - (u[j+1, i] if j < i else u[1, i])
                right += (u[j, i-1] if j < i else u[1, j-1]) + u[j+1, i+1]
                assert xi[j, i] == right
                head = (j == 1) + u[1, j-1] - u[1, j]
                assert T[j, i] == (head if i == j else T[j, i-1]) - xi[j, i]
                assert u[j, i] == sum(T[j+r, i+r] for r in range(D-i))
            if min(xi.values()) >= 0:
                fixed += 1
                assert min(T.values()) >= 0
                assert all(pairing[a] == pairing[b] for a, b in gaps)
            if D == 3 and {b: c for b, c in m.items() if c} == {2: 1, (1, 2): 1, (2, 2): -1}:
                mixed += 1
                assert not any(xi.values())
            count += 1
    assert count == 759 and mixed == 1
    print("triangles", count, "nonnegative pairings", fixed, "mixed example", mixed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    graphs()
    units()
    triangle()

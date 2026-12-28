"""第 329 篇的有限算例。标准库。小参数用来核对恒等式，不验证渐近阈值或一般定理。"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from cmath import exp, pi


def auxiliary():
    # h=x(x+1) 或 x^2，所有局部选定根分别为 -1 和 0。
    shifts = weights = lifts = 0
    for multiple in (False, True):
        def r(l):
            return 0 if multiple or l == 1 else -1

        def lam(l):
            return l * l if multiple else l

        def h(l, x):
            t = r(l) + l * x
            a, b = divmod(t * (t if multiple else t + 1), lam(l))
            assert not b
            return a

        def regular(l, p, x):
            return (2 * x if multiple else 2 * l * x + 2 * r(l) + 1) % p != 0

        def fibers(l, p):
            return Counter(h(l, x) % p for x in range(p) if regular(l, p, x))

        for l, D in product(range(1, 10), range(1, 12)):
            i, rem = divmod(r(l) - r(l * D), l)
            assert not rem and 0 <= i < D and D <= lam(D) <= D ** 2
            for x in range(1, 18):
                assert D * x - i >= 1
                assert h(l, D * x - i) == lam(D) * h(l * D, x)
                shifts += 1
            for p in (3, 5, 7, 11):
                if D % p == 0:
                    continue
                old, new = fibers(l, p), fibers(l * D, p)
                for y in range(p):
                    assert new[y] == old[lam(D) * y % p]
                    weights += 1
        for l, p in product(range(1, 8), (2, 3, 5, 7)):
            for x in range(1, p + 1):
                derivative = 2 * x if multiple else 2 * l * x + 2 * r(l) + 1
                s = 0
                while derivative % p == 0:
                    derivative //= p
                    s += 1
                E = 2 * s + 1
                for j in (E, E + 1, E + 2):
                    c = Counter(h(l, x + p ** (E - s) * z) % (p ** j)
                                for z in range(p ** (j - E + s)))
                    assert c == Counter({h(l, x) % (p ** E) + p ** E * z: p ** s
                                         for z in range(p ** (j - E))})
                    lifts += 1
    return shifts, weights, lifts


def reflection():
    # 逐字核对单个块内的割和折叠。把矩阵元除以该行的对角元。
    words = cuts = crossings = 0
    for L in range(3, 7):
        for line in permutations(range(L)):
            words += 1
            arr = [line.index(i) for i in range(L)]
            for _ in range(L - 1):
                for i in range(L - 1):
                    if arr[i] > arr[i + 1]:
                        arr[i], arr[i + 1] = arr[i + 1], arr[i]
            assert arr == list(range(L))
            for i, j in combinations(range(L), 2):
                a, b = line[i], line[j]
                diagonal = 0
                total = Q(0)
                for x, y in combinations(range(L), 2):
                    after = list(line)
                    after[x], after[y] = after[y], after[x]
                    if after.index(a) < after.index(b):
                        continue
                    if (x, y) == (i, j):
                        diagonal += 1
                    else:
                        assert y - x > j - i
                        total += Q(1, (10 * L * L) ** ((y - x) - (j - i)))
                        crossings += 1
                assert diagonal == 1 and total <= Q(1, 10)
                cuts += 1
    # 小模型只检验图的定义，不把这些参数用于文中的概率估计。
    letters = tuple(permutations(range(3)))
    def shift(q):
        return q[1:] + q[:1]

    def edge(u, v):
        return sum(shift(a) == b for a, b in zip(u, v)) >= 2

    vertices = list(product(letters, repeat=3))
    smaller = list(product(letters, repeat=2))
    pos = [a for a in letters if a.index(0) < a.index(1)]
    assert len(pos) == len(letters) // 2
    edges = {(u, v) for u, v in product(vertices, repeat=2) if edge(u, v)}
    assert all(u != v and (v, u) not in edges for u, v in edges)
    cycle = [tuple((i + j) % 3 for i in range(3)) for j in range(4)]
    assert all(((u,) * 3, (v,) * 3) in edges for u, v in zip(cycle, cycle[1:]))
    def flip(u):
        return (tuple(1 - i if i < 2 else i for i in u[0]),) + u[1:]
    assert {(flip(u), flip(v)) for u, v in edges} == edges
    assert {(u, i + 3 * pos.index(q)) for u in smaller for q in pos for i in range(3)} == set(
        product(smaller, range(9)))
    factors = 0
    for u, v in product(smaller, repeat=2):
        if edge(u, v):
            for a, b in product(pos, repeat=2):
                assert ((a,) + u, (b,) + v) in edges
                factors += 1
    return words, cuts, crossings, len(edges), factors


def e(t):
    return exp(2j * pi * float(t % 1))


def close(a, b):
    assert abs(a - b) <= 5e-10 * max(1., abs(a), abs(b)), (a, b)


def specialization():
    # 第 6 节的相位和归一化。以平方多项式为例，lambda(D)=D^2。
    # 直接选取小模数和截断值来检验等式，不使用其大小假设以外的推论。
    n, m, q, R = 593, 2, 3, 35
    D = m * q
    step = D ** 2
    small = (n + step - 1) // step
    A = [x for x in range(1, n + 1) if (7 * x * x + 3 * x + 1) % 17 < 6]
    tested = 0
    for a in range(D):
        J = [x for x in A if (x - a) % D == 0]
        f = [x for x in A if (x - a) % m == 0]
        for num in range(R):
            xi = Q(num, R)
            direct = D / n * sum(e(-x * xi) for x in J)
            fixed = sum(m / n * sum(e(-x * (xi + Q(w, q))) for x in f) * e(Q(a * w, q))
                        for w in range(q))
            close(direct, fixed)
            short = 0
            for j in range(1, step + 1):
                if (j - a) % D:
                    continue
                c = j - step
                points = [t for t in range(1, small + 1) if step * t + c in A]
                short += e(-c * xi) * sum(e(-step * t * xi) for t in points) / small
            close(direct, step * small / n * D / step * short)
            tested += 1
    return tested


def multiplier():
    # 对有符号、非对称的核直接比较两个双线性式。用非实输入防止漏检共轭和反号。
    n = 17
    f = lambda x: complex(x % 5 - 1, (x + 3) % 4) / 6 if 1 <= x <= 7 else 0j
    g = lambda x: complex((x + 2) % 7, 2 - x % 5) / 8 if 8 <= x <= n else 0j
    k = lambda x: ((3 * x) % 11 - 4) / n if 1 <= x <= n else 0.
    direct = sum(k(b - a) * f(a) * g(b) for a, b in product(range(1, n + 1), repeat=2)) / n
    assert abs(direct.imag) > 1e-6
    def hat(fun, t):
        return sum(fun(x) * e(-t * x) for x in range(1, n + 1))
    for m in (2 * n + 1, 3 * n):
        values = [Q(j, m) for j in range(m)]
        via = sum(hat(k, -t) * hat(f, -t) * hat(g, t) for t in values) / (n * m)
        close(direct, via)

    # 给 f(x)=x^2 在各奇素数的非零平方剩余赋不等权重。
    cases = 0
    for p in (3, 5, 7):
        reps = {x * x % p: x for x in range(1, p)}
        total = sum(y + 1 for y in reps)
        weights = {x: Q(p * (y + 1), total) for y, x in reps.items()}
        for j in (1, 2, 3):
            m = p ** j
            for a in range(1, m):
                if not a % p:
                    continue
                actual = sum(weights.get(x % p, 0) * e(Q(a * x * x, m)) for x in range(m)) / m
                target = (sum(Q(y + 1, total) * e(Q(a * y, p)) for y in reps) if j == 1 else 0)
                close(actual, target)
                cases += 1
    return cases


def conditional():
    # 完整支撑子族，并非全部支撑。逐个纤维检查条件 Parseval 等式。
    primes = {2, 3, 5}
    points = list(range(-4, 37))
    def f(x):
        return complex(1 - x % 5, 2 - x % 7) / 5
    supports = [set(), {2}, {5}, {2, 3}, {2, 5}, primes]
    def subsets(S):
        for j in range(len(S) + 1):
            for t in combinations(sorted(S), j):
                yield set(t)
    def labels(S, units=False):
        return [dict(zip(sorted(S), a)) for a in product(*(range(int(units), p) for p in sorted(S)))]
    def freq(a):
        return sum((Q(x, p) for p, x in a.items()), Q(0))
    def value(B, z):
        return sum(sum(f(x) * e(-freq(a) * x) for x in points)
                   * e(sum((Q(a[p] * z[p], p) for p in B), Q(0))) for a in labels(B, True)) / len(points)
    table = {(i, tuple(z.items())): value(B, z) for i, B in enumerate(supports) for z in labels(primes)}
    tested = 0
    for J in subsets(primes):
        for z in labels(J):
            lhs, rhs = 0, 0
            for i, B in enumerate(supports):
                if not J <= B:
                    continue
                outside = labels(primes - J)
                lhs += sum(abs(table[i, tuple(sorted((z | other).items()))]) ** 2
                           for other in outside) / len(outside)
                for a in labels(B - J, True):
                    coeff = sum(f(x) * e(-freq(a) * x)
                                * prod(p * (x % p == z[p]) - 1 for p in J) for x in points) / len(points)
                    rhs += abs(coeff) ** 2
            close(lhs, rhs)
            tested += 1
    return tested


def induction():
    count = 0
    for k, d in product(range(2, 31), (2, 6, 216, 10 ** 40)):
        gamma = Q(1, 1000 * k * 2 ** k)
        eta = Q(1, 100 * k)
        nu = eta / (10 * 2 ** k)
        beta = nu / 100
        tau = beta * gamma / (1000 * k * (d + 1))
        sigma = gamma * tau / 4
        assert eta / (4 * 2 ** (k - 1)) == 5 * nu
        assert 6 * beta + tau < 7 * beta < 1 and (d - 2) * tau < beta / 2
        assert max(-nu + Q(5, 2) * beta, -eta + 2 * beta) < -beta * gamma / 4
        assert eta + 4 * beta - 1 < -Q(99, 100)
        assert 2 * eta + 4 * beta - (1 - eta / 8) / k < -Q(97, 100 * k)
        assert beta * gamma / 2 - tau - sigma == tau * (500 * k * (d + 1) - 1 - gamma / 4) > 0
        assert beta * gamma / 4 - (3 * d + 2) * tau - sigma == tau * (
            250 * k * (d + 1) - (3 * d + 2) - gamma / 4) > 0
        count += 1
    # 展开式中非空子集取交错正负号。允许质量为零。
    U = range(5)
    measures = [Q(1, p ** 4) for p in (3, 5, 7, 11)] + [Q(0)]
    for vals in product((Q(-2, 3), Q(1, 4), Q(1)), repeat=len(U)):
        actual = prod(vals) - prod(a - b for a, b in zip(vals, measures))
        expansion = sum((-1) ** (j + 1) * prod(measures[i] if i in B else vals[i] for i in U)
                        for j in range(1, 6) for B in combinations(U, j))
        assert actual == expansion
    return count, 3 ** len(U)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    print("progressions, fibers, uniform lifting", auxiliary())
    print("words, cuts, off-diagonal terms, edges, inherited factors", reflection())
    print("specialized frequencies", specialization())
    print("bilinear signs and weighted local coefficients", multiplier())
    print("conditional fibers", conditional())
    print("exponents and exceptional signs", induction())

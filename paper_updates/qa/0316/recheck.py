"""第 316 篇的有限核对。手工录入公式，使用精确有理运算，不验证一般分类定理。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product


def moment(nu, i, j):
    return sum(c * a[i] * a[j] for a, c in nu.items())


def push(nu, x):
    hist = Counter()
    for (v, u), c in nu.items():
        hist[v + x*u] += c
    return dict(hist)


def lattice():
    # 第 3–4 节。仿射行 (v,u) 在 0、1 两点处求值。U=(0,1)。
    half = F(1, 2)
    nu = {(0, 1): half, (1, -1): half, (0, 0): -half, (1, 0): -half}
    C = ((0, -half), (-half, 1))
    assert sum(nu.values()) == 0
    assert all(sum(c*a[i] for a, c in nu.items()) == 0 for i in range(2))
    assert all(moment(nu, i, j) == C[i][j] for i, j in product(range(2), repeat=2))
    checks = 0
    for t in product((-2, -1, 0, 1, 2), repeat=4):
        d = dict(zip(product((-1, 2), (-2, 1)), (F(z, 3) for z in t)))
        mu = Counter()
        for (x, y), c in nu.items():
            for (a, b), w in d.items():
                mu[x+a, y+b] += c*w
        assert sum(mu.values()) == 0
        for x in range(2):
            assert all(v == 0 for v in push(mu, x).values())
        for i, j in product(range(2), repeat=2):
            assert moment(mu, i, j) == sum(d.values())*C[i][j]
        checks += 1
    # 正、负部各取对应的两个行向量，并同时添 k 行 (0,1)。
    for k in range(1, 33):
        positive = [(0, 1), (1, -1)] + [(0, 1)]*k
        negative = [(0, 0), (1, 0)] + [(0, 1)]*k
        for x in range(2):
            assert Counter(v+x*u for v, u in positive) == Counter(v+x*u for v, u in negative)
        eta = F(k, 2)
        for rows, target in ((positive, 1), (negative, eta/(1+eta))):
            square = sum(((v+u)-v)**2 for v, u in rows)
            assert F(square, k+2) == target
    return checks, 32


def path_weights():
    # 引理 5.3。直接按区间加权，包含零权重与接近严格上界的情形。
    count = 0
    for n in range(1, 49):
        for rho in (F(0), F(1, 2*n), F(99, 100*n)):
            assert 0 <= rho < F(1, n)
            ends = [F(0)] + [(F(1, t)-rho)/(1-rho) for t in range(n, 0, -1)]
            steps = [b-a for a, b in zip(ends, ends[1:])]
            assert min(steps) > 0 and sum(steps) == 1
            for t in range(1, n+1):
                w = sum(z if j <= n-t else rho*z for j, z in enumerate(steps))
                assert w == F(1, t)
                count += 1
    return count


def multiply(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def group_order():
    # 式 (23)、(24)、(30) 证明中的次序。在 S_3 中核对乘法恒等式，
    # 不将这个有限群当作原文的自由群。式 (24) 另用三坐标直积。
    p = list(permutations(range(3)))
    one = p[0]
    def times(*a):
        w = one
        for g in a:
            w = multiply(w, g)
        return w
    count = 0
    for u, v, g, b in product(p, repeat=4):
        h = times(inv(v), g, v)
        a = times(h, b)
        assert times(u, inv(v), g) == times(u, a, inv(times(v, b)))
        assert times(u, g, inv(times(v, b))) == times(
            u, g, inv(b), inv(u), u, inv(v))
        count += 1
    pair = 0
    def rows(*entries):
        return tuple(times(*r) for r in zip(*entries))
    def inverse(row):
        return tuple(map(inv, row))
    for g, h, a, e in product(p, repeat=4):
        u, v, c, d = (h, a, e), (g, h, a), (a, e, g), (e, g, g)
        b = (inv(g), inv(h), e)
        t, z = rows(v, b), rows(c, inverse(d))
        assert t[:2] == (one, one) and z[2] == one
        assert rows(t, z) == rows(z, t)
        assert rows(u, inverse(v), z) == rows(u, b, c, inverse(rows(t, d)))
        pair += 1
    return count, pair


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def line(a, b, p):
    return (b[1]-a[1])*(p[0]-a[0]) - (b[0]-a[0])*(p[1]-a[1])


def determinant(matrix):
    a = [list(map(F, row)) for row in matrix]
    n = len(a)
    acc = 1
    for j in range(n):
        idx = next(i for i in range(j, n) if a[i][j])
        if idx != j:
            a[idx], a[j] = a[j], a[idx]
            acc = -acc
        pivot = a[j][j]
        acc *= pivot
        for i in range(j+1, n):
            f = a[i][j]/pivot
            a[i] = [x-f*y for x, y in zip(a[i], a[j])]
    return acc


def interpolation():
    # 推论 7.4 的二次插值。十个点中任选五个，逐一隔离各点。
    points = [circle(F(i)) for i in range(-4, 5)] + [(F(-1), F(0))]
    assert len(set(points)) == 10
    cases = 0
    for sample in combinations(points, 5):
        for a in sample:
            b, c, d, e = (z for z in sample if z != a)
            for z in sample:
                assert (line(b, c, z)*line(d, e, z) != 0) == (z == a)
            cases += 1
    # 命题 7.6。直接生成特化矩阵，而非预置行列式。
    c = [(1, *circle(F(t))) for t in (0, 1, -1)]
    grid = [[x*y for x in u for y in v] for u, v in product(c, repeat=2)]
    assert determinant(c) == 2
    assert determinant(grid) == 64
    return cases, determinant(grid)


def derivations():
    # 命题 7.7。在有理函数及其导数都写出之后，才代入有理参数。
    # 每个数对表示 (a, (1+t^2)a'/2)。不在有理数域上定义非零导子。
    count = moments = 0
    for t in (F(1, 9), F(9, 80), F(113, 1000), F(11, 96), F(7, 60)):
        s = 1+t*t
        u, v = circle(t)
        du = (s/2)*(-2*t*s - (1-t*t)*2*t)/s**2
        dv = (s/2)*(2*s-4*t*t)/s**2
        assert du == -v and dv == u
        labels = []
        for a, b, da, db, w in ((u, v, du, dv, 1), (u, -v, du, -dv, 1),
                               (F(1), F(0), F(0), F(0), -2)):
            for x, y in ((1, 0), (0, 1), (-1, 0), (0, -1)):
                r = (1, a*x-b*y, b*x+a*y)
                dr = (0, da*x-db*y, db*x+da*y)
                assert r[1]**2+r[2]**2 == 1
                labels.append((w, r, dr))
        assert len({r for _, r, _ in labels}) == 12
        tests = [(1, 0), (t, s/2), (t*t, t*s), (1/s, -t/s), (u, du), (v, dv)]
        for i, j in product(range(3), repeat=2):
            target = 4 if i == j and i else 0
            assert sum(w*r[i]*r[j] for w, r, dr in labels) == 0
            assert sum(w*dr[i]*r[j] for w, r, dr in labels) == 0
            assert sum(w*dr[i]*dr[j] for w, r, dr in labels) == target
            moments += 3
            for (a, da), (b, db) in product(tests, repeat=2):
                val = sum(w*(dr[i]*a+r[i]*da)*(dr[j]*b+r[j]*db)
                          for w, r, dr in labels)
                assert val == target*a*b
                count += 1
    return moments, count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("复算须启用断言。")
    print("convolutions and pairs", lattice())
    print("synchronized weights", path_weights())
    print("permutation products", group_order())
    print("interpolants and determinant", interpolation())
    print("moment entries and derivation tests", derivations())

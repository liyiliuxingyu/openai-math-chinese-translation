"""第 297 篇的独立有限检查。这里只检验列出的具体实例，不验证一般证明。"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import acosh, cosh, dist, isclose, log, sinh, sqrt
from collections import Counter


def chromatic():
    """定理 1.1 所用独立数界及第 3 节末的精确色数公式。两侧用不同递推计算。"""
    counts = Counter()
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            neighbors = [0] * n
            for j, (x, y) in enumerate(edges):
                if (mask >> j) & 1:
                    neighbors[x] |= 1 << y
                    neighbors[y] |= 1 << x
            if any(not ((neighbors[i] >> j) & 1 or (neighbors[i] >> k) & 1 or (neighbors[j] >> k) & 1)
                   for i, j, k in combinations(range(n), 3)):
                continue

            @lru_cache(None)
            def colors(vertices):
                if not vertices:
                    return 0
                x = vertices & -vertices
                rest = vertices ^ x
                best = n
                subset = rest
                while True:
                    block = x | subset
                    if not any((block >> i) & 1 and neighbors[i] & block for i in range(n)):
                        best = min(best, 1 + colors(vertices ^ block))
                    if not subset:
                        return best
                    subset = (subset - 1) & rest

            @lru_cache(None)
            def matching(vertices):
                if not vertices:
                    return 0
                i = vertices.bit_length() - 1
                rest = vertices ^ (1 << i)
                candidates = rest & ~neighbors[i]
                best = matching(rest)
                while candidates:
                    j = candidates & -candidates
                    best = max(best, 1 + matching(rest ^ j))
                    candidates ^= j
                return best

            full = (1 << n) - 1
            assert colors(full) == n - matching(full) >= (n + 1) // 2
            counts[n] += 1
    assert counts == {1: 1, 2: 2, 3: 7, 4: 41, 5: 388, 6: 5789}, counts
    print("独立数至多二的带标号图，色数与补图匹配数", sorted(counts.items()))


def tree_points():
    """式 (2.9)、(2.10)。各段包含全部顶点及每条边的中点，也包括退化段。"""
    pairs = points = 0
    for parents in [(), (0,), (0, 1, 2, 3, 4), (0, 0, 0, 0, 0), (0, 0, 1, 1, 2), (0, 1, 1, 2, 3)]:
        n = len(parents) + 1
        size = 2 * n - 1
        idx = range(size)
        d = [[(0 if i == j else size) for i in idx] for j in idx]
        for j, i in enumerate(parents):
            middle = n + j
            for x in [i, j + 1]:
                d[x][middle] = d[middle][x] = 1
        for k, i, j in product(idx, repeat=3):
            d[i][j] = min(d[i][j], d[i][k] + d[k][j])
        triples = [(a, b, p) for a, b in product(range(n), repeat=2)
                   for p in idx if d[a][p] + d[p][b] == d[a][b]]
        for a, b, p in triples:
            for x in idx:
                assert d[x][p] == max(d[a][x] - d[a][p], d[b][x] - d[b][p])
                points += 1
            for c, e, q in triples:
                assert d[p][q] == max(d[u][w] - d[u][p] - d[w][q] for u in (a, b) for w in (c, e))
                pairs += 1
    print("树上线段点恒等式，配对和单点", pairs, points)


def hyperbolic():
    """式 (2.4)–(2.8)。一组含重合标记点、重合方向和不同半径的双曲构型。"""
    rays = [(1, 0), (0, 1), (-1, 0), (3/5, 4/5), (4/5, 3/5)]
    data = [(0, rays[0]), (0, rays[1])] + list(product([0.25, 1.5, 3.0], rays))
    idx = range(len(data))
    r = [t for t, _ in data]
    z = [(cosh(t), x * sinh(t), y * sinh(t)) for t, (x, y) in data]

    def length(x, y):
        return acosh(max(1.0, x[0]*y[0] - x[1]*y[1] - x[2]*y[2]))

    h = [[0.] * len(data) for _ in data]
    raw_max = 0.
    for i, j in product(idx, repeat=2):
        q = dist(data[i][1], data[j][1]) / 2
        h[i][j] = min(r[i], r[j], -log(q) if q else float('inf'))
        d = length(z[i], z[j])
        rhs = cosh(r[i] - r[j]) + 2*sinh(r[i])*sinh(r[j])*q*q
        assert isclose(cosh(d), rhs, rel_tol=2e-12)
        raw_max = max(raw_max, abs(d - r[i] - r[j] + 2*h[i][j]))
    assert raw_max <= 4
    a = [row[:] for row in h]
    for m, i, j in product(idx, repeat=3):
        a[i][j] = max(a[i][j], min(a[i][m], a[m][j]))
    dt = [[r[i]+r[j]-2*a[i][j] for j in idx] for i in idx]
    for i, j in product(idx, repeat=2):
        assert h[i][j] <= a[i][j] <= h[i][j] + log(len(data)-1)
        assert a[i][j] <= min(r[i], r[j])
        assert abs(dt[i][j] - length(z[i], z[j])) <= 4 + 2*log(len(data)-1)
    for i, j, m in product(idx, repeat=3):
        assert a[i][j] >= min(a[i][m], a[m][j])
    segments = []
    for i, j in product(idx, repeat=2):
        d = length(z[i], z[j])
        for theta in (0, 0.5, 1):
            t = theta*d
            x = z[i] if d == 0 else tuple((sinh(d-t)*u+sinh(t)*v)/sinh(d) for u, v in zip(z[i], z[j]))
            assert abs(length(z[i], x) - t) < 2e-6
            segments.append(([(i, theta*dt[i][j]), (j, (1-theta)*dt[i][j])], x))
    err = max(abs(length(x, y) - max(dt[i][j]-t-u for i, t in p for j, u in q))
              for p, x in segments for q, y in segments)
    assert err <= 11*(4+2*log(len(data)+1))
    print("双曲线段比较，点对数与最大距离误差", len(segments)**2, round(err, 8))


def inverse_roots():
    """正定配对块及其正定逆平方根。用有理数精确检验第二次归一化。"""
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    def multiply(a, b):
        return [[dot(row, col) for col in zip(*b)] for row in a]

    def product_pair(a, b):
        return [[a, b], [b, a]]

    units = product_pair(1, 0)
    count = 0
    for p, q in combinations(range(1, 20), 2):
        u, v = F(q*q-p*p-2*p*q, q*q+p*p), F(q*q-p*p+2*p*q, q*q+p*p)
        if not 0 < u < 1 < v:
            continue
        c = 1-u*u
        assert v*v == 1+c
        d = product_pair(1, -c)
        b = product_pair((1/u+1/v)/2, (1/u-1/v)/2)
        assert all(x > 0 for row in b for x in row)
        assert multiply(multiply(b, d), b) == units
        # 省去 R、H 共同的 1/sqrt(2) 因子，不影响正交性和大小比较。
        r, h = [1, -1], [1, 1]
        assert dot(r, multiply(d, b)[0]) == v
        assert dot(r, [dot(row, h) for row in multiply(d, b)]) == 0
        for x, y in product(range(-4, 1), repeat=2):
            assert abs(dot(r, [x, y])) <= -dot(h, [x, y])
        count += 1
    assert count > 0
    print("有理数正定块、精确正交补和异组符号估计", count)


def constants():
    """第 3 节的常数。从阈值处用有理数检验最后的秩增益。"""
    for j in range(1, 101):
        a = F(1, j)
        k = 5*j * ((5*j - 1).bit_length() + 1)
        c = F(1, 40*k)
        tau = c/2340
        delta = tau**4/3
        assert tau <= F(1, 8) and delta <= min(F(1, 3*8**4), c/12)
        assert F(2, 5) - delta/2 - F(5, 2)*tau**2 > F(3, 10)
        assert delta/2 + F(5, 2)*tau**2 + delta <= 3*tau**2
        assert 3 + F(128, 49) == F(275, 49)
        assert c/9 - 64*tau - F(275, 49)*tau**2 >= c/9-65*tau >= c/12 > 0
    print("矩阵障碍的 100 组有理参数")


if __name__ == "__main__":
    tree_points()
    hyperbolic()
    inverse_roots()
    constants()
    chromatic()


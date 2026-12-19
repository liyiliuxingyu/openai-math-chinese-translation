"""第 246 篇的有限算例。只使用有理数与整数，不作一般性证明。"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
from random import Random


def coupling():
    count = 0
    for u in ((0,), (-6, -1, 0, 1, 5), (-1, -1, 0, 2), (2, 4, 7, 8, 10, 13)):
        m = Q(sum(u), len(u))
        var = sum((x - m)**2 for x in u) / len(u)

        def g(t):
            return (t - m) * abs(t - m) / 2

        for v in sorted(set(permutations(u))):
            a = max(y - x for x, y in zip(u, v))
            assert sum(map(g, u)) == sum(map(g, v))
            for x, y in zip(u, v):
                if x < y:
                    assert Q((y-x)**2, 4) <= g(y)-g(x) <= (y-x)*(abs(x-m)+abs(y-m))/2
            second = Q(sum((y - x)**2 for x, y in zip(u, v)), len(u))
            assert a >= 0 and second**2 <= 64 * a**2 * var
            count += 1
    return count


def chi(s, x):
    return (-1)**((s & x).bit_count())


def projectors(n, w):
    # 按次数对特征标作加权正交化。返回 D^{-1} Π_k D，避免引入平方根。
    cube = range(2**n)
    basis = []
    rows = [[[Q(0) for y in cube] for x in cube] for k in range(n + 1)]
    for s in sorted(cube, key=int.bit_count):
        v = [Q(chi(s, x)) for x in cube]
        for b, norm in basis:
            scale = sum(v[x] * w[x] * b[x] for x in cube) / norm
            v = [v[x] - scale * b[x] for x in cube]
        norm = sum(v[x]**2 * w[x] for x in cube)
        assert norm > 0
        basis.append((v, norm))
        p = rows[s.bit_count()]
        for x, y in product(cube, repeat=2):
            p[x][y] += v[x] * v[y] * w[y] / norm
    for x, y in product(cube, repeat=2):
        assert sum(p[x][y] for p in rows) == int(x == y)
    return rows


def grading(n, coeff, stats):
    size = 2**n
    cube = range(size)
    grades = range(n+1)
    pairs = list(product(cube, repeat=2))
    degree = max((s.bit_count() for s in cube if coeff[s]), default=0)
    p = [sum(coeff[s]*chi(s, x) for s in cube) for x in cube]
    f = [1 if t >= 0 else -1 for t in p]
    stats['zeros'] += int(0 in p)
    # 对整数值多项式统一加 1/2，包括恒零的情形。
    w = [abs(t + Q(1, 2)) for t in p]
    h = [chi(size-1, x)*f[x] for x in cube]
    assert all(h[x]*w[x] == chi(size-1, x)*(p[x]+Q(1, 2)) for x in cube)
    proj = projectors(n, w)
    m = {(x, y): sum((k-Q(n, 2))*proj[k][x][y] for k in grades) for x, y in pairs}
    # D^{-1} M D 的转置位置相乘恰为原矩阵元素的模平方。
    e = {(x, y): m[x, y]*m[y, x] for x, y in pairs}
    dist = {(x, y): (x ^ y).bit_count() for x, y in pairs}
    assert all(0 <= e[xy] <= Q(1, 4) for xy in pairs if dist[xy])
    assert sum(dist[xy]*e[xy] for xy in pairs) <= sum(e.values()) == Q(n*size, 4)
    diagonal = sum(e[x, x] for x in cube)
    far = sum(e[xy] for xy in pairs if dist[xy] >= 2)
    edges = [xy for xy in pairs if dist[xy] == 1]
    assert sum(Q(1, 4)-e[xy] for xy in edges) == diagonal+far <= 2*diagonal
    sensitive = {(x, y) for x, y in edges if f[x] != f[y]}
    assert sensitive == {(x, y) for x, y in edges if h[x] == h[y]}
    energy = sum((h[x]+h[y])**2 * e[x, y] for x, y in pairs)
    assert len(sensitive) <= 2*energy
    # 以迹计算各块的 Hilbert–Schmidt 范数平方，分别核对两个边际。
    def block(r, s, signs):
        return sum(proj[s][x][y]*proj[r][y][x]*signs[x]*signs[y] for x, y in pairs)

    law = {}
    for r, s in product(grades, repeat=2):
        law[r, s] = block(r, s, h) / size
        assert law[r, s] >= 0
        if r + s < n - degree:
            assert law[r, s] == 0
            stats['zero_blocks'] += 1
        if abs(r-s) > 1:
            for i in range(n):
                assert block(r, s, [chi(1 << i, x) for x in cube]) == 0
                stats['tridiagonal'] += 1
    for k in grades:
        assert sum(law[k, j] for j in grades) == Q(comb(n, k), size)
        assert sum(law[j, k] for j in grades) == Q(comb(n, k), size)
    second = sum((r+s-n)**2 * a for (r, s), a in law.items())
    assert second == energy/size and second**2 <= 16 * degree**2 * n
    assert Q(len(sensitive), size)**2 <= 64 * degree**2 * n
    stats['polynomials'] += 1


def noise(n, q, stats):
    # 穷举 a、b、z、J，比较 (X,Y) 的联合分布与独立噪声模型。
    cube = range(2**n)
    observed = Counter()
    for b in product(range(q), repeat=n):
        for z in range(2**q):
            bits = sum(((z >> j) & 1) << i for i, j in enumerate(b))
            for chosen in range(q):
                mask = sum((j == chosen) << i for i, j in enumerate(b))
                for a in cube:
                    x = bits ^ a
                    observed[x, x ^ mask] += 1
    total = 2**(n+q)*q**(n+1)
    assert sum(observed.values()) == total
    for x, y in product(cube, repeat=2):
        assert Q(observed[x, y], total) == Q((q-1)**(n-(x^y).bit_count()), 2**n*q**n)
    stats['bucket_samples'] += total
    for pattern in range(2**(2**n)):
        f = [chi(1 << x, pattern) for x in cube]
        spectrum = [Q(sum(chi(s, x)*f[x] for x in cube), 2**n) for s in cube]
        ns = Q(sum(count for (x, y), count in observed.items() if f[x] != f[y]), total)
        rho = 1-Q(2, q)
        assert ns == sum((1-rho**s.bit_count()) * spectrum[s]**2 for s in cube)/2
        error = 0
        for x in cube:
            smoothed = sum(rho**s.bit_count()*spectrum[s]*chi(s, x) for s in cube)
            error += abs(f[x]-smoothed)
        assert error / 2**n == 2*ns
        stats['noise_functions'] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    stats = Counter(couplings=coupling())
    for n in (1, 2):
        for coeff in product((-1, 0, 1), repeat=2**n):
            grading(n, coeff, stats)
    rng = Random(246)
    for d in range(4):
        for _ in range(16):
            grading(3, [rng.randrange(-3, 4) if i.bit_count() <= d else 0 for i in range(8)], stats)
    for n, q in product(range(1, 4), range(2, 5)):
        noise(n, q, stats)
    print(dict(stats))


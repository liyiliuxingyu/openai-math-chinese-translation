"""第 270 篇的有限代数算例。不检验连续分布或原证明。"""
from fractions import Fraction as F
from itertools import permutations


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def det(a):
    """按排列展开，避免浮点舍入以及依赖 Gram 分解。"""
    n = len(a)
    total = 0
    for p in permutations(range(n)):
        term = (-1)**sum(i < j and p[i] > p[j] for i in range(n) for j in range(n))
        for i in range(n):
            term *= a[i][p[i]]
        total += term
    return total


def quad(a, x):
    # 用 Cramer 法则解正定线性方程。
    v = det(a)
    assert v > 0
    return sum(c * F(det([row[:i] + [u] + row[i+1:] for row, u in zip(a, x)]), v)
               for i, c in enumerate(x))


def frame():
    zs = [[F(t, 12) for t in z] for z in ((3, -1, 2), (0, 2, 1), (2, 4, -2))]
    k, m = len(zs[0]), len(zs)
    for d in range(k+m+1, k+m+11):
        s = [[int(i == h) for i in range(k)] for h in range(k)]
        # 条件密度中的行列式因子先平方。略去不依赖于投影的常数。
        value = F(1)
        for j, z in enumerate(zs):
            cost = 1 - quad(s, z)
            assert 0 < cost < 1
            old = det(s)
            value *= cost**(d-j-k-2) / old
            s = [[t - z[i]*z[h] for h, t in enumerate(row)]
                 for i, row in enumerate(s)]
            assert det(s) == old * cost
        assert value == det(s)**(d-k-m-1)
    return k, m


def gram():
    # 五维空间中以同一非零点为基点，取单位球面上的四点。
    z = [F(t, 7) for t in (1, 0, 2, -1, 3)]
    ts = [[F(t, 5) for t in x] for x in
          ((0, 3, 0, 4, 0), (3, 0, -4, 0, 0), (4, 0, 0, 0, 3), (0, 4, 3, 0, 0))]
    n = 0
    for order in permutations(ts):
        vecs, basis, heights = [], [], []
        for t in order:
            assert dot(t, t) == 1
            v = [x-y for x, y in zip(t, z)]
            vecs.append(v)
            for b in basis:
                c = dot(b, v)/dot(b, b)
                v = [x-c*y for x, y in zip(v, b)]
            assert dot(v, v) > 0 and all(dot(b, v) == 0 for b in basis)
            heights.append(dot(v, v))
            basis.append(v)
            g = [[dot(x, y) for x in vecs] for y in vecs]
            for k in (1, 2, 3, 4):
                # 式 (43) 两边平方，逐一比较所有非空前缀。
                rhs = F(1)
                for h in heights:
                    rhs *= h**(-k)
                assert det(g)**(-k) == rhs
                n += 1
    return n


def exponents():
    for d in range(16, 10001):
        k = q = d//8
        alpha = F(d, 2)
        assert q >= 2 and F(d, 16) <= k <= F(d, 8)
        assert alpha-k-q >= 1 and d-1-alpha >= 1
        # 将壳层核、密度界与积分球体积中半径的指数合并。
        assert -alpha+(alpha-k)+k == 0
        if d < 32:
            continue
        k = q = d//4
        beta = d-1-q
        assert k+q <= d and beta-k-(q-2) == d+1-3*k >= F(d, 4)+1
        assert F((q-1)*(beta-k)+beta, q) == beta-k*(1-F(1, q))
        k = p = d//16
        lam = F(d-1, 2)
        assert k+p <= d and p >= 2 and k >= F(d, 32)
        assert lam-k-(p-2) >= F(3*d, 8)+F(3, 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("须启用断言")
    dims = frame()
    checks = gram()
    exponents()
    print(f"OK 0270 frame {dims}, d=7..16; Gram tests={checks}; "
          "Riesz d=16..10000, projection d=32..10000")


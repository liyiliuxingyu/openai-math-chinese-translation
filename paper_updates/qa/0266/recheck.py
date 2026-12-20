"""第 266 篇的有限抽查。手录公式和参数，无随文程序，不验证一般性结论。"""
from fractions import Fraction as Q
from math import isqrt


def hermite(m):
    """第 6.3 节。在首单元上重建零端点导数求积权重。"""
    xs = [Q(i, m - 2) for i in range(m - 1)]

    def product(roots):
        c = [Q(1)]
        for x in roots:
            # 升幂系数，乘以 t-x。
            c = [b - x*a for a, b in zip(c + [0], [0] + c)]
        return c

    z = product(xs)
    weights = []
    for x in xs:
        c = product(y for y in xs if y != x)
        denom = sum(a*x**i for i, a in enumerate(c))
        # 加入一个在所有插值点消失的多项式，使基函数的首阶导数在零点消失。
        p = [(a - c[1]*b/z[1]) / denom for a, b in zip(c + [0], z)]
        assert p[1] == 0
        weights.append(sum(p[i]*i/(i-1) for i in range(2, m)))
    for k in range(m):
        if k != 1:
            assert sum(q*x**k for q, x in zip(weights, xs)) == (Q(k, k-1) if k else 0)
    return m - 1


def noise():
    """引理 7.1 的三槽有理实例，以及第 7 节末的方差分配。"""
    direction = [Q(3, 5), Q(-4, 5), Q(0)]
    v = [Q(16, 17)*x for x in direction]
    # D_s=1，P 在 v 所在的直线上有特征值 15/17，在正交补上为恒等映射。
    assert sum(x*x for x in v) <= 1
    p = [[int(i == j) - Q(2, 17)*x*y for j, y in enumerate(direction)]
         for i, x in enumerate(direction)]
    for i in range(3):
        for j in range(3):
            assert sum(a*b for a, b in zip(p[i], p[j])) + v[i]*v[j]/4 == int(i == j)
    for scale in [Q(1), Q(1, 3), Q(2, 7)]:
        var = scale**2
        assert var/4 + 3*var/4 == var
        pre = var/4 + var/2
        assert pre == 3*var/4 and pre + var/4 == var


def solve(a, b):
    """有理数消元。"""
    a = [row[:] + [rhs] for row, rhs in zip(a, b)]
    for i in range(len(a)):
        pivot = a[i][i]
        assert pivot
        a[i] = [el/pivot for el in a[i]]
        for j, row in enumerate(a):
            if i != j and row[i]:
                a[j] = [x - row[i]*y for x, y in zip(row, a[i])]
    return [row[-1] for row in a]


def spectrum(d):
    """第 9 节。用 Chebyshev 基和有理数运算检查式 (9.4)、(9.7)。"""
    # 在 T_d 的零点上用 T_0,...,T_{d-1} 展开 2/(3+x)。
    # x T_0=T_1，x T_j=(T_{j-1}+T_{j+1})/2，末项 T_d 消失。
    a = [[Q(3*int(i == j)) for j in range(d)] for i in range(d)]
    a[1][0] = Q(1)
    for j in range(1, d):
        a[j-1][j] += Q(1, 2)
        if j + 1 < d:
            a[j+1][j] += Q(1, 2)
    coeff = solve(a, [Q(2)] + [Q(0)]*(d-1))

    # 由半网格余弦和计算二、三因子乘积的平均值。
    def average(k):
        assert abs(k) < 2*d
        return int(k == 0)

    def pair(i, j):
        return Q(average(i+j) + average(i-j), 2)

    den = 10**80
    z = isqrt(2*den**2)
    lo, hi = Q(z, den), Q(z+1, den)
    assert lo**2 < 2 < hi**2
    rlo, rhi = 3 - 2*hi, 3 - 2*lo
    pairs = 0
    for q in range(d//2):
        n = 2*q + 1
        assert n < d and 4*q+1 < 2*d
        for i in range(q+1):
            for j in range(q+1):
                assert pair(i, j) * (2 if i else 1) == int(i == j)
                assert (pair(n+i, j) + pair(n-i, j))/2 == 0
                pairs += 1
        # 均值为 d 乘以 T_n 与倒数展开式的离散内积。
        mu = d * sum(c*pair(n, i) for i, c in enumerate(coeff))
        # n 为奇数。以包含首项的区间及余项上界的下界作严格比较。
        left, right = -d*rhi**n/lo, -d*rlo**n/hi
        bound = lo*d*rlo**(2*d-n)/(1-rlo)
        assert max(abs(mu-left), abs(mu-right)) <= bound
    return pairs, d//2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("须启用断言")
    counts = sum(hermite(m) for m in range(3, 11))
    noise()
    tests = [spectrum(d) for d in range(2, 25)]
    print("首单元单项式", counts, "协方差元素 9，方差尺度 3，频率对",
          sum(t[0] for t in tests), "均值与余项", sum(t[1] for t in tests))

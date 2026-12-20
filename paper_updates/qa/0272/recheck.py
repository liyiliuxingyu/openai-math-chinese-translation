"""第 272 篇的有理数算例及有限维数检查。程序由译者编写，未作概率证明验证。"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import factorial, prod


@cache
def half_gamma(n):
    """Γ(n/2) 的精确有理系数，奇数 n 时另有公因子 sqrt(π)。"""
    assert n > 0
    k, odd = divmod(n, 2)
    if odd:
        return F(factorial(2 * k), 4**k * factorial(k))
    return F(factorial(k - 1))


def beta_moment(a, b, q):
    """两个形状参数分别为 a/2 和 b/2。整数平移不改变奇偶性。"""
    assert b > 0 and a > 0 and a + 2 * q > 0
    return (half_gamma(a + 2 * q) * half_gamma(a + b)
            / (half_gamma(a) * half_gamma(a + b + 2 * q)))


def check_negative(a, b, ell, bound):
    # 式 (6) 的有限乘积与式 (5) 的伽马比独立求值。
    assert 0 <= ell and 2 * ell < a
    factors = [F(a + b - 2 * t, a - 2 * t) for t in range(1, ell + 1)]
    assert all(1 <= x <= bound for x in factors)
    assert prod(factors) == beta_moment(a, b, -ell)
    assert prod(factors) <= bound**ell


def beta_samples():
    mixture = residual = latitude = affine = 0
    for d in (64, 65, 95, 96, 127, 128, 257, 512, 1024):
        ell, k = d // 32, d // 16
        for D, b in product(((3 * d + 3) // 4, d), (1, 2, k)):
            n = D - b
            # 式 (29) 包括只含一行的块。
            check_negative(n, b, ell, 2)
            residual += 1
            if b == 1:
                assert n == D - 1
                continue
            for j in (1, 2, k - 1):
                a, astar = n - j, D - 1 - j
                other = astar - a
                assert other == b - 1 and other + j - 1 == b + j - 2
                # 式 (21)。j=1 时 X 恒为一，不取形状参数为零的贝塔分布。
                for q in range(1, 7):
                    z = beta_moment(a, other, q)
                    x = 1 if j == 1 else beta_moment(astar, j - 1, q)
                    assert z * x == beta_moment(a, other + j - 1, q)
                    mixture += 1
                check_negative(a, other, ell, 2)  # 式 (28)
                latitude += 1
        for n in ((d + 1) // 2 + 2, d):
            check_negative(n - k, k, ell, 3)  # 式 (53)
            affine += 1
    print("moment identities", mixture, "products (28), (29), (53)", latitude, residual, affine)


def dimensions():
    # 只检验列出的算术条件，不能据此选定论文中“充分大”的阈值。
    for d in range(64, 10001):
        k, ell = d // 16, d // 32
        assert k * 32 >= d and 2 * ell * 32 >= d
        # 第 5 节，取允许范围中的小维数、最大块长及最大的先前方向数。
        D = (3 * d + 3) // 4
        n, j = D - k, k - 1
        assert 16*n >= 11*d and 16*(n - j) >= 10*d
        assert 16*(n - j - 2*ell) >= 9*d
        assert 8*(n - 2*ell) >= 5*d
        for lam in (1024, 1025, 4096, 10000):
            # 式 (30) 中 c_* 为 2^(-16)。
            left = 5*d*(F(32*lam, 2**16) + 1) + 2*ell*(3 - lam)
            mid = 5*d + (F(160, 2**16) - F(1, 64))*d*lam
            assert left <= mid <= 5*d - F(d*lam, 128) <= -3*d
        # 第 6 节式 (36) 的余量，及式 (45) 的第一项指数。
        n = (d + 1) // 2
        assert 16*n - d - 32*k >= 5*d and 16*(n - k - 2) >= d
        # 第 7 节取 ℓ=0 的最小维数，核对管状邻域估计和式 (53)。
        assert 4*(n + 2 - 2*ell - d//8 - k) >= d + 8
        assert 8*(n + 2 - k - 2*ell) >= 3*d
        # 第 8 节取 j=1 的最小维数，实数指数 γ=d/32。
        assert 64*ell >= d
        assert 32*(n + 2 - 2*ell) - d >= 13*d + 64
        assert 32*(n + 2 - ell) - d >= 14*d + 64
    print("dimensions", 64, 10000)


def simulation():
    # 式 (56) 的四维正交分解。H 为后两个坐标轴的张成空间。
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y, strict=True))

    count = 0
    for h, t, z, x in product((F(3, 5), F(5, 13)), (F(0), F(-3, 5), F(7, 25)),
                              ((F(3, 5), F(4, 5)), (F(-12, 13), F(5, 13))),
                              ((1, 2, 3, 4), (3, -9, 0, 2), (-1, 0, 1, 0))):
        r = {F(3, 5): F(4, 5), F(5, 13): F(12, 13)}[h]
        scale = {F(0): 1, F(-3, 5): F(4, 5), F(7, 25): F(24, 25)}[t]
        c, rho = (h, r*t), r*scale
        target = c + tuple(rho*v for v in z)
        assert dot(target, target) == 1
        assert dot(x, target) == dot(x[:2], c) + rho*dot(x[2:], z)
        count += 1
    print("latitude label tests", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    beta_samples()
    dimensions()
    simulation()

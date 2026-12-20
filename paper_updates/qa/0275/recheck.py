"""第 275 篇的局部复算。译者编写，仅检查所列恒等式的有限组算例。"""
from fractions import Fraction as Q
from itertools import product


def capped_gap():
    """式 (2.6)、(2.13)。x'=x，y'=λy，λ 表示 Λ_k。"""
    samples = [Q(i, d) for d in (1, 7, 13) for i in (1, 2, 5, 31)]
    count = 0
    for x, y, rate in product(samples, repeat=3):
        gap = x * y / (x + y)
        assert 0 < gap < min(x, y)
        assert gap * y / (y - gap) == x
        # 直接对分子和分母求导，再和文中的对数导数比较。
        dx, dy = x, rate * y
        num_prime = dx * y + x * dy
        deriv = (num_prime * (x + y) - x * y * (dx + dy)) / (x + y)**2
        ratio = x / y
        assert deriv / gap == (1 + ratio * rate) / (1 + ratio)
        assert min(1, rate) <= deriv / gap <= max(1, rate)
        count += 1
    return count


def sweep():
    """引理 2.9。检验 x = b + a u^k，u > 0 时的逆速度对数导数。"""
    count = 0
    for a, b, k, u in product((1, 3, 7), (-5, 0, 4), range(2, 8),
                              (Q(3, 2), Q(5, 2), Q(17, 3), Q(101, 7))):
        x = b + a * u**k
        if x <= 0:
            continue
        # w(x) 与 (x-b)^((1-k)/k) 成正比。
        independent = Q(1 - k, k) / (x - b)
        first = a * k * u**(k - 1)
        second = a * k * (k - 1) * u**(k - 2)
        assert independent == -second / first**2
        count += 1
    return count


def separation_scale():
    """式 (3.35) 最后的等号。z 为 Z_n，ratio 为 exp(g)，rate 为 Λ_n。"""
    count = 0
    for z, ratio, rate, delta in product((10, 100, 10000), (2, 37, 503),
                                          (Q(1, 5), Q(1), Q(117)),
                                          (Q(1, 11), Q(1), Q(101), Q(800))):
        slope = delta / rate
        weighted = ratio / delta * z * slope / (1 + slope)
        assert weighted == z * ratio / (rate + delta)
        count += 1
    return count


def right_edge():
    """按式 (3.40) 选取 B_1 后，核对右端的两个一次项系数。"""
    count = 0
    for width, offset, step in product(range(2, 16), range(1, 7), range(1, 9)):
        kappa = Q(1, width)
        c3 = kappa + (1 - kappa) * Q(offset, 7)
        threshold = (1 - kappa) / (c3 - kappa)
        assert 1 + kappa * (threshold - 1) == c3 * threshold
        b1 = threshold + Q(step, 11)
        assert 1 + kappa * (b1 - 1) < c3 * b1
        count += 1
    return count


if __name__ == "__main__":
    print("带上限的对数间隙", capped_gap())
    print("实格扫掠中的逆速度", sweep())
    print("斜率与前一层精度尺度", separation_scale())
    print("右边界上的权与衰减", right_edge())

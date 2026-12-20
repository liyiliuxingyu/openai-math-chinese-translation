"""第 277 篇局部复算。仅检验有限样本中的恒等式，不验证极限、谱型或遍历性。"""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import gcd, pi


def phase(x):
    return exp(2j*pi*float(x % 1))


def chart():
    """式 (2.5)–(2.7)。取零均值的光滑周期项的原函数为 sin(2πu)/8。"""
    from math import sin
    count = 0
    for n, c, v, a, u in product((13, 70, 153), (3, 8), (Q(-3, 7), Q(1, 2)),
                                  (-0.75, 0.18, 0.93), (-0.1, 0.07, 0.997)):
        k = round(n*(v+c))
        delta = Q(k, n)-v-c
        assert abs(delta) <= Q(1, n)
        theta = 0.17

        def lift(x):
            return k*x+n*sin(2*pi*x)/8

        def speed(y):
            return 1/n+sin(2*pi*y)/n**2

        def coords(t, x, y):
            return x, y, t-lift(x)

        def step(t, x, y, sign):
            z = x+sign*speed(y)
            return t+lift(z)-lift(x), z, y

        def close(x, y):
            assert max(abs(i-j) for i, j in zip(x, y)) < 2e-11

        assert abs(lift(u+1)-lift(u)-k) < 2e-11
        data = theta, u, a
        old, new = coords(*data), step(*data, 1)
        close(step(*new, -1), data)
        close(step(*step(*data, -1), 1), data)
        close(coords(*new), (old[0]+speed(old[1]), *old[1:]))
        close((old[2]+lift(old[0]), old[0], old[1]), data)
        count += 1
    return count


def frequencies():
    """式 (2.18)–(2.19)。线性抖动段上，比较两次换元与直接求导得到的因子。"""
    count = 0
    for n, j, a, slope in product((4, 7, 19), (-55, -1, 3, 46),
                                   (Q(1, 8), Q(6, 7)), (Q(1, 3), Q(10))):
        s = Q(j, n)

        def freq(x):
            return j*(Q(1, n)+(x*slope+Q(1, 5))/n**2)

        t = freq(a)
        assert n*t-j == s*(a*slope+Q(1, 5))
        h = Q(1, 1000)
        assert h/(n*abs(freq(a+h)-t)) == 1/(abs(s)*slope)
        count += 1
    return count


def moments():
    """式 (3.8)、(3.11)、(3.13)、(3.18)。直接求和，独立核对负号、模数和归一化。"""
    count = 0
    for p in (6, 30, 210):
        units = [k for k in range(p) if gcd(k, p) == 1]
        sums = [sum(phase(Q(-k*h, p)) for k in units) for h in range(p)]
        assert max(abs(t.imag) for t in sums) < 1e-12
        for k in range(-2*p, 2*p+1):
            z = [phase(Q(k*h, p)) for h in range(p)]
            assert abs(sum(z)/p-int(k % p == 0)) < 1e-12
            assert abs(sum(a*b for a, b in zip(sums, z))/p-int(gcd(k, p) == 1)) < 1e-12
            count += 1
        # 以带虚部的复振幅检查正指数约定下反演得到的密度。
        gamma, d = Q(1, 80), 0.4+0.3j
        grid = [Q(j, 37) for j in range(37)]
        vals = [1+2*gamma*(d*phase(-z)).real for z in grid]
        for ell in range(-9, 10):
            coeff = sum(y*phase(ell*z) for y, z in zip(vals, grid))/len(grid)
            expected = {0: 1, 1: gamma*d, -1: gamma*d.conjugate()}.get(ell, 0)
            assert abs(coeff-expected) < 1e-12
        for z in grid:
            avg = sum(1+2*gamma*(gcd(m, p) == 1)*(d*phase(-z)).real for m in range(p))/p
            assert abs(avg-(1+2*gamma*len(units)/p*(d*phase(-z)).real)) < 1e-12
    return count


if __name__ == "__main__":
    print("坐标变换和逆映射", chart())
    print("实频率与换元因子", frequencies())
    print("剩余类求和的样本数", moments())


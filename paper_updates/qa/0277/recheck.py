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


def product_model():
    """式 (4.12)、(4.13)、(4.17)。枚举相位网格，取均值比较二阶矩、方差和交叉项。"""
    from math import exp as real_exp, prod

    count = 0
    # 各相位的 Laurent 次数不超过 3，五次单位根的平均值给出这些项的积分。
    grid = [phase(Q(i, 5)) for i in range(5)]
    b = [0.5+0.25j, -0.75+0.25j, -0.5j]
    weights = [0.25, 0.25, 0.5]
    beta = sum(t*v for t, v in zip(weights, b))
    previous = 1-2j
    for n, q in product((1, 2, 3, 4), (beta, 1.5j, -1)):
        lam = 1/25
        delta = n*lam**2
        assert delta <= 1/100
        a = [v-q for v in b]
        rows = []
        for zz in product(grid, repeat=n):
            h = [prod(1+2*lam*(v*z.conjugate()).real for z in zz) for v in a]
            assert min(h) > 0
            r = sum(t*y for t, y in zip(weights, h))
            rows.append((h, r, q+sum(zz)/(n*lam)))

        def avg(f):
            return sum(f(*row) for row in rows)/len(rows)

        assert abs(avg(lambda h, r, d: r)-1) < 1e-12
        assert avg(lambda h, r, d: (r-1)**2) <= (
            2*delta*abs(beta-q)**2+162*real_exp(18*delta)*delta**2)
        for i, x in enumerate(a):
            assert abs(avg(lambda h, r, d: h[i])-1) < 1e-12
            for j, y in enumerate(a):
                target = (1+2*lam**2*(x*y.conjugate()).real)**n
                assert abs(avg(lambda h, r, d: h[i]*h[j])-target) < 1e-12
            assert abs(avg(lambda h, r, d: h[i]*d)-b[i]) < 1e-12
            var = (1-lam**2*abs(x)**2)/(n*lam**2)
            assert abs(avg(lambda h, r, d: h[i]*abs(d-b[i])**2)-var) < 1e-10
            err = avg(lambda h, r, d: h[i]*abs(previous+d-3*b[i])**2)
            assert abs(err-abs(previous-2*b[i])**2-var) < 1e-10
            count += 1
    return count


def square_root():
    """式 (4.14)、(5.6)–(5.7)。在有理离散模型中保留零密度的补项。"""
    for i in range(65):
        t = Q(i, 8)
        x = t*t
        remainder = t-(1+(x-1)/2-(x-1)**2)
        assert remainder == (t-1)**2*(t*t+2*t+Q(1, 2)) >= 0
    count = 0
    for values in product((Q(0), Q(1, 2), Q(1), Q(3, 2)), repeat=3):
        # 每个纤维有两个正交方向，平坦向量选在第二个方向。
        out = [(a/a, Q(0)) if a else (Q(0), Q(1)) for a in values]
        assert all(b*b+c*c == 1 and a*b == a and a*c == 0
                   for a, (b, c) in zip(values, out))
        distance = sum((b-a)**2+c*c for a, (b, c) in zip(values, out))/len(values)
        assert distance == sum((a-1)**2 for a in values)/len(values)
        assert distance == 1+sum(a*a-2*a for a in values)/len(values)
        count += 1
    return count


if __name__ == "__main__":
    print("坐标变换和逆映射", chart())
    print("实频率与换元因子", frequencies())
    print("剩余类求和的样本数", moments())

    print("独立相位下的二阶矩及预测误差", product_model())
    print("含白化补项的离散样本数", square_root())

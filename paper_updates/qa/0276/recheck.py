"""第 276 篇的局部复算。使用有理数及有限求和，不验证微分方程的解或极限环数的全局界。"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def sine_moment(n):
    """正弦偶次幂在一个周期上的积分除以 π，由分部积分递推。"""
    t = Q(2)
    for k in range(1, n+1):
        t *= Q(2*k-1, 2*k)
    return t


def amplitude():
    """引言，代入 x=2X cos(t)，提出 4πX²，按 z=X² 升幂排列。"""
    # cos^(2i) sin² 的积分等于 cos^(2i) 与 cos^(2i+2) 的积分之差。
    a, b, c = [f * 4**i * (sine_moment(i)-sine_moment(i+1))
               for i, f in enumerate([5, -10, 1])]
    assert [a, b, c] == [5, -10, 2]
    for z in [1, 4]:
        assert a+b*z+c*z**2 == -3
    # 写两个根为 u±sqrt(v)，分别核对常数项与根号项。
    u, v = -b/(2*c), (b*b-4*a*c)/(4*c*c)
    assert (u, v) == (Q(5, 2), Q(15, 4))
    assert a+b*u+c*(u**2+v) == 0 and b+2*c*u == 0
    assert u > 0 and u*u > v > 0
    return a, b, c


def arc_moments():
    """式 (2.9)。二项式展开 (w²-y²)^i，逐项积分，再除以 2w。"""
    for i, den in enumerate([3, 15, 105], 1):
        norm = 2**i * factorial(i)
        for w in [Q(1, 4), Q(1), Q(5, 3), Q(7)]:
            integ = deriv = Q(0)
            for j in range(i+1):
                term = Q((-1)**j * comb(i, j), norm) * w**(2*i-2*j)
                power = 2*j+1
                integ += term * 2*w**power/power
                deriv += term * (2*i-2*j)/w * 2*w**power/power
            # 两个边界值均为零。
            assert integ == 2*w**(2*i+1)/den
            assert integ/(2*w) == w**(2*i)/den
            assert (w*deriv-integ)/(2*w**2) == 2*i*w**(2*i-1)/den
    return 12


def energy():
    """式 (7.1)–(7.3)。代入未扰动圆，按 s² 的正次幂排列 Q(s,0)/π 的系数。"""
    coeff = [-f*sine_moment(j) for j, f in enumerate((4, -Q(20, 3), Q(8, 5)), 1)]
    assert coeff == [-4, 5, -1]
    for s, d in [(1, 6), (2, -48)]:
        assert sum(a*s**(2*j) for j, a in enumerate(coeff, 1)) == 0
        assert sum(2*j*a*s**(2*j-1) for j, a in enumerate(coeff, 1)) == d
    return coeff


def width_formula():
    """式 (3.23) 对宽度求导，和式 (3.24) 的右端对照。"""
    count = 0
    for r, ratio, v, dv in product((Q(1, 3), Q(1), Q(3)), (Q(-2, 3), Q(0), Q(1, 5)),
                                    (Q(-1, 2), Q(0), Q(3, 7)), (Q(-2), Q(0), Q(2))):
        h = ratio * r
        num, den = r*v+h, r*r-h*h
        derivative = ((r*dv+2*v)*den-num*2*(r-h*v))/den**2
        dl = dv/(1-v*v)
        assert derivative == r*(1-v*v)/den * (dl-2*h/den)
        count += 1
    return count


def fit_transport():
    """式 (3.28) 的末两行代回两个线性方程，样本仅取 G>0。"""
    count = 0
    for p, q, r, s in product((Q(1, 3), Q(1), Q(2), Q(5)), repeat=4):
        det = p*s-q*r
        if det <= 0:
            continue
        for drift in (Q(-2, 7), Q(0), Q(3)):
            a, b = s*drift/det, -r*drift/det
            assert p*a+q*b == drift
            assert r*a+s*b == 0
            assert s-r*q/p == det/p
            count += 1
    return count


if __name__ == "__main__":
    print("引言的振幅方程", amplitude())
    print("抛物线弧的变分及其导数", arc_moments())
    print("一周能量商的系数及两根处的导数已核对", energy())
    print("宽度恒等式的导数", width_formula())
    print("条件导数与拟合参数的输运", fit_transport())

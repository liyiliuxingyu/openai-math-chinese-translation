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


def endpoint_algebra():
    """用端点变量的二阶 Taylor 系数复核式 (4.19) 的第一等号和式 (4.28)。"""
    def mul(x, y):
        return tuple(sum(x[i]*y[k-i] for i in range(k+1)) for k in range(3))

    def inv(x):
        a, b, c = x
        return 1/a, -b/a**2, (b*b-a*c)/a**3

    count = reduced = 0
    for m, n, ell, w, sch in product((Q(1, 3), Q(1), Q(7, 2)), (Q(1, 2), Q(1), Q(7, 2)),
                                     (Q(1, 3), Q(1), Q(5)), (Q(-1), Q(0), Q(2, 7)),
                                     (Q(-2), Q(0), Q(1))):
        # 以 m 作局部坐标。n'=ℓ，ℓ'=ℓw，ℓ''=ℓ(𝒮+3w²/2)。
        x = m, Q(1), Q(0)
        y = n, ell, ell*w/2
        g = ell, ell*w, ell*(sch+3*w*w/2)/2
        den = inv((1+ell, g[1], g[2]))
        def moment(a, b):
            return mul(tuple(t-u for t, u in zip(mul(g, a), b)), den)
        _, xp, xx = moment(inv(x), inv(y))
        _, zp, zz = moment(x, y)
        det = 2*(xp*zz-zp*xx)
        d = (m-n)*sch+(1-2*n/m+ell*(2*m/n-1))*w+(m+n)*w*w/2
        assert det == ell**2*(m+n)**2*d/(m*m*n*n*(1+ell)**3)
        count += 1
        if m == n:
            continue
        b = 1/n**2-1/m**2
        f = 2*(1/m**3+1/n**3)/b
        a0 = 6/m**4+6*ell/n**4-f*(2*ell/n**3-2/m**3)
        ab = -2/m**3+2*ell/n**3-f*(1/m**2+ell/n**2+(1+ell)/(m*n))+(1+ell)*b/(m+n)
        num = ell*m**4-2*ell*m**3*n+2*m*n**3-n**4
        assert a0 == 2*(m+n)*num/(m**4*n**4*(m-n))
        assert ab == -(1+ell)*(m+n)**2/(m**2*n**2*(m-n))
        reduced += 1
    return count, reduced


def scaled_baseline():
    """引理 4.4 第三种情形。式 (4.40)–(4.44) 的若干有理点，两种 T 符号及 T=0。"""
    signs = set()
    count = 0
    for z in [Q(6, 5), Q(3, 2), Q(2), Q(3), Q(5)]:
        values = [Q(1, 100), Q(1, 5), Q(2, 3), Q(8, 9)]
        if z > 2:
            values.append((z-2)/(z**2*(2*z-1)))
        for ell in values:
            w = 2*(ell*z**3*(z-2)+2*z-1)/(z**2*(z+1))
            t = 2*ell*z**3-ell*z*z-z+2
            a = 2*ell*z**3-3*ell*z*z+3*z-2
            g = 1-2/z+ell*(2*z-1)
            j = 2*ell*z**4-2*ell*z**3-ell*z*z+z*z+2*z-2
            assert (g+(z+1)*w)*z*z == j
            assert min(w, a, j) > 0
            base = 3*(ell*ell-1/z**2)/2
            assert (z-1)*base+g*w+(z+1)*w*w/2 == (z-1)*a*t/(2*z**4)
            assert 1/z-ell-w == -(z-1)*t/((z+1)*z*z)
            signs.add((t > 0)-(t < 0))
            count += 1
    assert signs == {-1, 0, 1}
    return count


def small_fit():
    """引理 5.1。由前三个弧矩在单位宽度处的值和导数求二次拟合的校正项。"""
    rows = [(Q(1, d), Q(2*j, d)) for j, d in enumerate((3, 15, 105), 1)]
    (a, c), (b, d), (x, y) = rows
    det = a*d-b*c
    assert det == Q(2, 45)
    slope, curvature = (x*d-y*b)/det, (a*y-c*x)/det
    assert (slope, curvature) == (-Q(1, 35), Q(2, 7))
    assert 2*curvature == Q(4, 7)
    return slope, curvature


def quintic_signs():
    """以 u=r² 代入，逐项对半整数幂求导，核对式 (6.5)、(6.7)、(6.9) 及四种分支。"""
    count = [0]*4
    for r, a, c, e in product((Q(1, 10), Q(1), Q(8, 3), Q(9)),
                               (0, 1, 3), (-2, 0, 1), (-1, 0, 2)):
        u = r*r

        def derivative(k):
            total = Q(0)
            for i, coef in enumerate((e, c, a)):
                term = coef * r**(2*i+1-2*k)
                for j in range(k):
                    term *= Q(2*i+1, 2)-j
                total += term
            return total

        third, second = derivative(3), derivative(2)
        gap = u*second-derivative(1)
        assert 8*r**5*third == 3*e-3*c*u+15*a*u*u
        assert 4*r**3*second == -e+3*c*u+15*a*u*u
        assert 4*r*gap == -3*e-3*c*u+5*a*u*u
        case = 2*(e < 0)+(c < 0)
        if case == 0 and not any((e, c, a)):
            assert derivative(0) == 0
        else:
            assert (derivative(0), third, second, gap)[case] > 0
        count[case] += 1
    assert all(count)
    return count


if __name__ == "__main__":
    print("引言的振幅方程", amplitude())
    print("抛物线弧的变分及其导数", arc_moments())
    print("一周能量商的系数及两根处的导数已核对", energy())
    print("宽度恒等式的导数", width_formula())
    print("条件导数与拟合参数的输运", fit_transport())
    print("端点行列式与两个系数", endpoint_algebra())
    print("基准因式分解", scaled_baseline())
    print("小宽度拟合", small_fit())
    print("按两项系数符号分组的样本数", quintic_signs())

"""第 280 篇。有限有理数算例只核对局部公式、因子和符号。"""
from fractions import Fraction as Q
from itertools import product


def unit(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def rotate(n, cs):
    x, y = n
    c, s = cs
    return c*x-s*y, s*x+c*y


def tangent(n):
    return -n[1], n[0]


def dot(v, w):
    return v[0]*w[0]+v[1]*w[1]


def reflection():
    """(2.2)–(2.5)。用平移圆使 h' 在大多数样本中不为零。"""
    count = 0
    for m, j, radius in product(range(-8, 9), range(1, 12), (1, 2, 3)):
        n = unit(Q(m, 4))
        c, s = unit(Q(j, 5))
        assert s > 0 and c*c+s*s == 1
        normal = rotate(n, (c, s))
        nxt = rotate(normal, (c, s))
        velocity = tangent(n)
        assert dot(velocity, normal) == s
        assert tuple(x-2*s*y for x, y in zip(velocity, normal)) == tangent(nxt)
        center = (Q(1, 5), Q(-1, 6))
        z = tuple(x+radius*y for x, y in zip(center, normal))
        h = radius+dot(center, normal)
        hp = dot(center, tangent(normal))
        hpp = -dot(center, normal)
        # S = 2 h(psi) sin(a)。分别用 psi 和 a 的偏导组合出两个端点导数。
        dpsi, da = 2*hp*s, 2*h*c
        assert dot(z, n) == h*c-hp*s == (da-dpsi)/2
        assert dot(z, nxt) == h*c+hp*s == (da+dpsi)/2
        dp = hp*c-h*s-hpp*s-hp*c
        dp_back = -hp*c-h*s-hpp*s+hp*c
        assert dp == dp_back == -radius*s < 0
        assert 2/dp < 0 < -2/dp_back
        count += 1
    return count


def envelopes():
    """非单位法向量下使用一次齐次支撑函数。检验平移椭圆的支撑直线及切向量。"""
    count = 0
    for i, j, a, b in product(range(-5, 6), range(-4, 5), (2, 3, 4), (1, 2)):
        if i == j == 0:
            continue
        cos, sin = unit(Q(i+j, 3))
        n = (cos/a, sin/b)
        shift = Q(i, 20), Q(j, 20)
        point = (shift[0]+a*cos, shift[1]+b*sin)
        support = 1+dot(shift, n)
        assert dot(point, n) == support
        assert dot(n, (-a*sin, b*cos)) == 0
        e = tangent(n)
        deriv = dot(shift, e)+a*a*n[0]*e[0]+b*b*n[1]*e[1]
        assert tuple((support*x+deriv*y)/dot(n, n) for x, y in zip(n, e)) == point
        count += 1
    return count


def weights():
    count = 0
    for n, k, K in product(range(-22, 23), range(-35, 36), (1, 2, 5, 11)):
        if n*n < 2*K:
            continue
        alpha = Q(K, n*n)
        assert 0 < alpha <= Q(1, 2)
        lhs = abs(n)-abs(k)-(1-alpha)*abs(n-k)
        assert lhs == (1-alpha)*(abs(n)-abs(k)-abs(n-k))+alpha*(abs(n)-abs(k))
        assert lhs <= Q(K, abs(n))
        assert 1+abs(n) <= (1+abs(k))*(1+abs(n-k))
        count += 1
    return count


def smoothing():
    count = 0
    r = 17
    for p, j in product((3, 7, 64), range(25)):
        width = lambda i: (1+Q(1, 2**i))/(2*p)
        err = lambda i: Q(1, p**(2*r)*2**((r+1)*i))
        assert width(j)-width(j+1) == Q(1, p*2**(j+2))
        factor = p**r*2**(r*j)
        # 去掉公共的常数 C，只比较 P 和 2 的幂。
        assert factor*err(j) == Q(1, p**r*2**j)
        assert factor*err(j)**2/err(j+1) == Q(2**(r+1), p**r*2**j)
        count += 1
    return count


def discrete_flux():
    """对有限 Dirichlet 链求和再代回，并逐列核对循环算子的恒等式。"""
    count = 0
    for q in range(2, 18):
        for l in (1, 3, -5):
            # t 只用作非零步长，不将有理步长当作圆周上的有理转角。
            t = Q(l, q)
            a = [Q(1, 4)+Q(i-q, 200) for i in range(q)]
            f = [Q((i*l+3)**2-4, q) for i in range(1, q)]
            offset = [t*t*sum(f[:j]) for j in range(q)]
            first = -sum(x/b for x, b in zip(offset, a))/sum(1/b for b in a)
            xi = [Q(0)]
            for x, b in zip(offset, a):
                xi.append(xi[-1]+(first+x)/b)
            assert xi[0] == xi[-1] == 0
            for i in range(1, q):
                assert (a[i]*(xi[i+1]-xi[i])-a[i-1]*(xi[i]-xi[i-1]))/t**2 == f[i-1]
            count += 1
        for col in range(q):
            # 取循环置换 T，使 (T x)_i=x_{i+1}，直接作用于每个基向量。
            r = [sum(Q(j, q) for j in range(q) if (i+j) % q == col) for i in range(q)]
            assert all(r[(i+1) % q]-r[i] == int(i == col)-Q(1, q) for i in range(q))
            count += 1
    return count


def newton_powers():
    """重算归纳中 d_0 与 2 的指数。"""
    count = 0
    for B, i in product((1, 2, 5, 8, 17, 32), range(22)):
        p = 4*B+4
        assert -B+Q(7, 4)*p-p == 2*B+3
        assert B*i-Q(7, 4)*p*i+p*(i+1) == p-(2*B+3)*i
        assert -B+Q(3, 4)*p == 2*B+3
        assert B*i-Q(3, 4)*p*i == -(2*B+3)*i
        count += 1
    return count


def inward():
    """取有理二阶喷射，检验固定法向角时的支撑函数二次项及反向反射。"""
    count = 0
    for j, k, speed in product(range(-7, 8), range(1, 10), (Q(1, 3), Q(1), Q(7, 5))):
        h, hp, hpp = Q(4+j, 3), Q(j, 7), Q(2*k-j, 3)
        rho = h+hpp
        da = speed/2
        # h(theta+a) cos(a) - h'(theta+a) sin(a)
        linear = (hp-hp)*da
        quadratic = ((hpp-h)/2-hpp)*da**2
        assert linear == 0 and -quadratic == rho*speed**2/8 > 0
        n, v = unit(Q(j, 5)), unit(Q(k, 4))
        def reflect(w):
            return tuple(x-2*dot(w, n)*y for x, y in zip(w, n))
        assert reflect(tuple(-x for x in reflect(v))) == tuple(-x for x in v)
        count += 1
    return count


if __name__ == "__main__":
    print("反射与扭转", reflection())
    print("椭圆支撑包络", envelopes())
    print("频率权重", weights())
    print("光滑化与归纳", smoothing())
    print("离散通量与循环投影", discrete_flux())
    print("Newton 归纳指数", newton_powers())
    print("向内位移与反向反射", inward())

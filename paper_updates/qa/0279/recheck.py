"""第 279 篇的有限算例，核对局部等式、符号及不等式，不验证正熵定理。"""
from fractions import Fraction as Q
from itertools import product


def transfers():
    """(1.1) 与 (2.2)–(2.3)。把移动项与其导数当作给定的数。"""
    count = 0
    for x, y, s, v in product((Q(-2, 3), Q(5, 4), Q(7, 6)), repeat=4):
        p, q = x, x-y
        a, b = x+y+s, y+s
        assert (a % 1, (a-b) % 1) == ((2*p+s-q) % 1, p % 1)
        # v = 2 + s'。比较标准坐标与转移坐标下的导数作用。
        for dx, dy in ((1, 0), (0, 1)):
            da, db = (v-1)*dx+dy, (v-2)*dx+dy
            assert (da, da-db) == (v*dx-(dx-dy), dx)
            assert (da-db, v*(da-db)-da) == (dx, dx-dy)
            count += 1
    return count


def shortfalls():
    """引理 2.1。以半整数为步长，正向与反向分别枚举见证区间。"""
    count = 0
    for n in range(1, 7):
        for steps in product((-2, 0, 1, 2), repeat=n):
            z = [0]
            for s in steps:
                z.append(z[-1]+s)
            loss = 2*n-z[-1]
            for c in (-1, 0, 1, Q(99, 50)):
                pairs = [(l, j) for j in range(1, n+1) for l in range(j)
                         if z[j]-z[l] < c*(j-l)]
                chosen = []
                for l, j in sorted(pairs, key=lambda p: p[0]-p[1]):
                    if all(j <= a or b <= l for a, b in chosen):
                        chosen.append((l, j))
                size = sum(j-l for l, j in chosen)
                assert (2-c)*size <= loss
                for side in (0, 1):
                    bad = {p[side] for p in pairs}
                    assert all(any(2*l-j <= t <= 2*j-l for l, j in chosen) for t in bad)
                    assert (2-c)*len(bad) <= 4*loss
                    count += 1
    return count


def boundary():
    """(3.4)、(3.5)、(3.12)。由两个独立初值解出边值。"""
    count = skipped = 0
    for v in product((-3, 0, 1, 4), repeat=5):
        def path(x, y):
            z = [x, y]
            for a in v:
                z.append(a*z[-1]-z[-2])
            return z
        t = path(0, 1)
        w = path(1, 0)
        u = path(1, Q(2, 3))
        for j in range(1, 7):
            assert u[j-1]*t[j]-u[j]*t[j-1] == 1
        for j in range(2, 6):
            if t[j] == 0 or t[j+1] == 0:
                skipped += 1
                continue
            r = Q(-w[j], t[j])
            b = Q(-w[j+1], t[j+1])
            z = path(1, r)
            assert (z[j-1], z[j], z[j+1]) == (Q(1, t[j]), 0, Q(-1, t[j]))
            assert b-r == Q(1, t[j]*t[j+1])
            assert u[1] == b+u[j+1]/t[j+1]
            assert b-r == 1/(t[j]**2*(v[j-1]-Q(t[j-1], t[j])))
            count += 1
    return count, skipped


def chains():
    """第 4 节。检验逆矩阵链的非对称位置指标和指数估计。"""
    c = Q(99, 100)
    count = 0
    for s in range(1, 5):
        for p in product(range(1, 5), repeat=s):
            if sum(p) != 4:
                continue
            for d in product(range(1, 8), repeat=s):
                z = sum(a*b for a, b in zip(p, d))
                h = -1+d[0]+d[-1]-c*z
                h += sum(min(a, b)-c*max(a, b) for a, b in zip(d, d[1:]))
                assert h <= -1+2*min(d)-(3*c-2)*z <= -1-Q(47, 100)*z <= -Q(72, 25)
                count += 1
    return count


def reciprocal():
    """第 4 节。由 S 乘以其倒数恒等于一，逐阶独立求导。"""
    from math import comb
    count = 0
    for s in (-3, -1, 1, 2):
        for a, b, d, e in product(range(-2, 3), repeat=4):
            v = [s, a, b, d, e]
            t = [Q(1, s)]
            for n in range(1, 5):
                t.append(-sum(comb(n, i)*v[i]*t[n-i] for i in range(1, n+1))/s)
            assert t[4] == (Q(24*a**4, s**5)-Q(36*a*a*b, s**4)
                            +Q(6*b*b+8*a*d, s**3)-Q(e, s*s))
            count += 1
    return count


def dirichlet():
    """式 (5.9)、(5.11) 的有限模型，主对角元任取，自变量的方向导数取 c_p U_p。"""
    count = 0
    for j in range(1, 6):
        for v in product((-3, -2, 2, 4), repeat=j):
            t = [1]
            for p, x in enumerate(v):
                t.append(x*t[p]-(t[p-1] if p else 0))
            assert t[j] != 0
            u = [Q(0)]*(j+1)
            u[j-1] = Q(1, t[j])
            for p in reversed(range(1, j)):
                u[p-1] = v[p]*u[p]-u[p+1]
            assert v[0]*u[0]-u[1] == 1
            for p in range(j):
                col = [t[min(l, p)]*u[max(l, p)] for l in range(j)] + [0]
                for l, x in enumerate(v):
                    assert x*col[l]-col[l-1]-col[l+1] == int(l == p)
            c = [Q((-1)**p*(p+2), 3) for p in range(j)]
            dt = [0]
            for p, x in enumerate(v):
                dt.append(c[p]*u[p]*t[p]+x*dt[p]-(dt[p-1] if p else 0))
            assert dt[j]/t[j] == sum(t[p]*u[p]**2*c[p] for p in range(j))
            count += 1
    return count


def dyadic():
    """(6.19) 和 (8.6) 之前的有限相消。只检验代数消去，不取极限。"""
    count = 0
    for w in product(range(-2, 3), repeat=4):
        def h(r, t):
            return 1-Q(abs(sum(w[i % 4] for i in range(r, r+t))), 2*t)

        def averages(t, f):
            return sum(f(h(r, t)) for r in range(4))/4

        def square(x):
            # 用有理数权重检验相消顺序。该权重无需满足封顶函数的光滑过渡条件。
            return x*x

        def mean(t):
            return averages(t, lambda x: x)

        j_sum, v_sum, g_sum = 0, 0, 0
        for n, r in product((1, 2, 4, 8), range(4)):
            a, b, c = h(r, n), h(r+n, n), h(r, 2*n)
            u = (a+b)/2
            j, v = c-u, (a-b)**2
            assert 0 <= u <= c <= 1
            assert v/4 == (a*a+b*b)/2-u*u <= (a*a+b*b)/2-c*c+2*j
            j_sum += j/4
            v_sum += v/4
            g_sum += (square(c)-(square(a)+square(b))/2)/4
            count += 1
        assert j_sum == mean(16)-mean(1)
        assert v_sum/4 <= averages(1, square)-averages(16, square)+2*j_sum
        assert g_sum == averages(16, square)-averages(1, square)
    return count


def rays():
    """(7.6) 的示例。外侧速度为 1，中间段可退化为一点的原像。"""
    delta = Q(1, 10)
    bound = 2+6/delta
    count = 0
    for length, speed in product((Q(k, 4) for k in range(4, 8)),
                                 (Q(0), Q(1, 4), Q(1, 2))):
        def x(t):
            return t-(1-speed)*max(0, min(t, length))
        for i, t in product(range(-16, 17), (1, 2, 3, 4, 8, 16, 32, 64, 128)):
            z, t = Q(i, 4), Q(t, 4)
            loss = t-abs(x(z+t)-x(z))
            assert 0 <= loss <= bound*length
            if z+t <= 0 or z >= length:
                assert loss == 0
            if z <= 0 and length <= z+t:
                u, v, d = -z, z+t-length, x(length)
                s = (u+v-d-abs(x(z+t)-x(z)))/2
                assert loss == length+d+2*s
                if s <= 0:
                    assert loss <= length+d <= 2*length
            count += 1
    return count


if __name__ == "__main__":
    print("坐标变换与导数", transfers())
    print("亏量计数", shortfalls())
    print("边值恒等式，另列分母为零的情形", boundary())
    print("逆矩阵链指数", chains())
    print("倒数的四阶导数", reciprocal())
    print("Dirichlet 逆矩阵和行列式的对数导数", dirichlet())
    print("二进尺度上的两半与整体", dyadic())
    print("双射线模型中的绝对亏量", rays())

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


if __name__ == "__main__":
    print("坐标变换与导数", transfers())
    print("亏量计数", shortfalls())
    print("边值恒等式，另列分母为零的情形", boundary())
    print("逆矩阵链指数", chains())
    print("倒数的四阶导数", reciprocal())

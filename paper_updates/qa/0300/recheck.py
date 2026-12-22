"""第 300 篇的有限复算。只检验所列实例及恒等式，不验证全部证明。"""
from fractions import Fraction as F
from itertools import product


def dyadic():
    """对短区间上的全部子集直接核对二进区间估计。"""
    cases = 0
    for k,m in product(range(3,6),range(4)):
        length = 2**m
        def free(s):
            return not any(all(a+i*d in s for i in range(k))
                           for a in s for d in range(1,length//(k-1)+1))
        sets = [{j for j in range(1,length+1) if mask >> (j-1) & 1}
                for mask in range(1 << length)]
        rk = max(len(s) for s in sets if free(s))
        for s in sets:
            shifted = {j+length-1 for j in s}
            assert free(shifted) == free(s)
            if free(shifted):
                assert sum(F(1,a) for a in shifted) <= F(len(s),length) <= F(rk,length)
                cases += 1
    print("二进区间的平移、计数和倒数和估计通过，检查",cases,"个不含相应等差数列的子集。")


def patches():
    """第 2 节。图 1 的坐标变换、唯一整数对与三角递推的若干实例。"""
    def S(x,y):
        return x-1,y-(1+x)/2
    q = F(1,4)
    vertices = {(x,y) for x,y in product((F(3,4),F(5,4)),
                (F(5,8),F(7,8),F(9,8),F(11,8))) if all(abs(i)==q for i in S(x,y))}
    assert vertices == {(F(3,4),F(5,8)),(F(5,4),F(7,8)),
                        (F(5,4),F(11,8)),(F(3,4),F(9,8))}
    pairs = [(x,y) for x,y in product(map(F,range(-2,4)),repeat=2)
             if max(map(abs,S(x,y))) <= q]
    assert pairs == [(1,1)]
    # 非降多项式 R_i = 2 + p + d_* + ∑_{j>i} Q_j²。
    checks = 0
    for D,p,T in product(range(1,6),range(2,7),range(1,10)):
        def loss(x,i):
            return 2+p+(2+p)**2+sum(q*q for q in x[i+1:])
        widths = [5+i for i in range(D)]
        major = widths[:]
        for i in reversed(range(D)):
            major[i] += T*loss(major,i)
        for _ in range(T):
            widths = [v+loss(widths,i) for i,v in enumerate(widths)]
            assert all(x<=y for x,y in zip(widths,major))
            checks += 1
    # 原检验 B=1 的得分及两次目标折减。
    for t in range(1,101):
        a,g = F(t,100),F(1,t)
        c = g/10
        assert a-(1-c)*a == c*a
        assert (1-c)*(1+g)*(1-c) > 1+g/2
    print("图 1 四个顶点与唯一整点、", checks, "步宽度递推、100 组目标折减通过。")


if __name__ == "__main__":
    dyadic()
    patches()


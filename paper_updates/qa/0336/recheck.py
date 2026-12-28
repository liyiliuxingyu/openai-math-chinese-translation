"""第 336 篇的有限模型复算。使用整数与有理数，不验证一般定理或渐近估计。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def subsets(A):
    B = A
    while B:
        yield B
        B = (B-1) & A
    yield 0


def fourier(c):
    # 在三个坐标上穷举全部布尔函数和所有自由集。以 h 为公共分母，
    # h*x_i-a 的方差为 a*b，因此平方系数可在有理数域内直接求得。
    E = 7
    bits = (1, 2, 4)
    for a, b in ((1, 4), (1, 1), (4, 1)):
        h = a+b
        p = F(a, h)
        var = p*(1-p)
        W = [{x: a**x.bit_count()*b**(A ^ x).bit_count() for x in subsets(A)} for A in range(8)]
        phi = [[prod((b if x & i else -a) for i in bits if S & i) for x in range(8)] for S in range(8)]
        for f in product(range(2), repeat=8):
            def coeff(A, S, y):
                return sum(w*phi[S][x]*f[x | y] for x, w in W[A].items())

            def influence(A, i, y):
                return F(sum(w*(f[x | y | i] != f[x | y]) for x, w in W[A ^ i].items()),
                         h**(A.bit_count()-1))

            M = {S: F(coeff(E, S, 0)**2, h**6*(a*b)**S.bit_count()) for S in subsets(E)}
            inf = {i: influence(E, i, 0) for i in bits}
            q = F(coeff(E, 0, 0), h**3)
            assert sum(v for S, v in M.items() if S) == q*(1-q)
            assert sum(S.bit_count()*v for S, v in M.items()) == var*sum(inf.values())
            for i in bits:
                for A in subsets(E ^ i):
                    assert coeff(E, A | i, 0) == a*b*(coeff(E ^ i, A, i)-coeff(E ^ i, A, 0))
                    c['differences'] += 1
            if all(f[x] <= f[x | i] for x in range(8) for i in bits):
                derivative = sum(F(W[E][x], h**3)*f[x]*(x.bit_count()-3*p)/var for x in range(8))
                assert derivative == sum(inf.values())
                c['monotone'] += 1
            for A in subsets(E):
                H = E ^ A
                for S in subsets(A):
                    lhs = sum(w*coeff(A, S, y)**2 for y, w in W[H].items())
                    lhs = F(lhs, h**(3+A.bit_count())*(a*b)**S.bit_count())
                    assert lhs == sum(M[S | D] for D in subsets(H))
                    c['restrictions'] += 1
                for i in bits:
                    if A & i:
                        assert sum(w*influence(A, i, y) for y, w in W[H].items()) == h**H.bit_count()*inf[i]
                        c['conditional_influences'] += 1
            c['functions_with_bias'] += 1


def capture(c):
    # 支撑边只用前 r+2 个顶点。按块与这些顶点的交分组，保留每组的真实重数。
    for r, k, n, m in ((3, 9, 110, 4), (4, 8, 97, 5)):
        assert r+1 <= m <= n
        # 检查 r*(k/r)^(r/(r-1))*(m-1)/(n-1) <= 1/2。
        assert (2*r*(m-1))**(r-1)*k**r <= (n-1)**(r-1)*r**r
        points = range(r+2)
        edges = [set(e) for e in combinations(points, r)]
        groups = [(set(T), comb(n-len(points), m-i))
                  for i in range(m+1) for T in combinations(points, i)]
        total = comb(n, m)
        assert sum(w for _, w in groups) == total
        for j in range(1, r+1):
            assert comb(m, j) >= m
        for e in edges:
            assert n*sum(w for T, w in groups if T & e) <= total*r*m
        for s in range(1, len(edges)+1):
            if s**(r-1)*r**r > k**r:
                break
            for S in combinations(edges, s):
                V = set.union(*S)
                deg = {u: sum(u in e for e in S) for u in V}
                u = min(deg, key=deg.get)
                assert 1 <= deg[u] <= F(r*s, len(V)) <= k
                assert deg[u]**r <= r**r*s**(r-1)
                one = captured = 0
                for T, w in groups:
                    free = sum(bool(e & T) for e in S)
                    if T & V == {u}:
                        assert free == deg[u]
                        one += w
                    if 1 <= free <= k:
                        captured += w
                assert one == comb(n-len(V), m-1)
                assert captured >= one >= F(total*m, 2*n)
                c[f'supports_r{r}'] += 1


if __name__ == '__main__':
    c = Counter()
    fourier(c)
    capture(c)
    assert c['functions_with_bias'] == 768 and c['monotone'] == 60
    print(dict(sorted(c.items())))

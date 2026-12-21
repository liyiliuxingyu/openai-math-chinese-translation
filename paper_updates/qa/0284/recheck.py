"""为第 284 篇另写的有限算例。用有理数核对公式，不验证一般证明。"""
from fractions import Fraction as F
from itertools import product


def example():
    # 第 1 节的多项式例子。分别累加两个相反方向的项。
    params = [F(k+1, k) for k in range(1, 21)] + [F(2**k) for k in range(2, 15)]
    for t in params:
        a, b = t, t**3
        da, db = -2*a*a + 2*b, a*a-b
        assert a*a < b and a*b == t**4
        assert da+db == t**3-t**2 > 0
        assert da+2*db == 0
    return len(params)


def moving_exponents():
    # h=2^(-n^2)，p_n=p+1/n。在底数变化时，不能按固定底数的连续性作等价代换。
    for n in range(2, 25):
        h = F(1, 2)**(n*n)
        for p in (-1, 0, 1):
            r = F(1, 2)**(p*n*n+n) / h**p
            assert r == F(1, 2)**n and r != 1
        # 另取三个固定的严格递减的指数。
        beta = [F(1, 2)**(j*n*n) for j in (3, 2, 1)]
        assert beta[0]/beta[1] == beta[1]/beta[2] == h
    return 23*3


def cuts():
    # 引理 3.1。所有边均位于有向循环中，允许孤立点及互不相交的循环。
    cycles = [(), ((0, 1),), ((0, 1), (2, 3)),
              ((0, 2, 1, 3),), ((0, 2, 1), (0, 3))]
    delta = F(1, 64)
    cases = strict = tested = 0
    for components in cycles:
        edges = [(u, v) for c in components for u, v in zip(c, c[1:]+c[:1])]
        rates = [F(i+3, 3) for i in range(len(edges))]
        assert not edges or delta*sum(rates) < min(rates)
        for level in product((-3, 0, 2), repeat=4):
            a = sorted(set(level))
            w = [F(i+1, 4)*(delta/4)**a.index(z) for i, z in enumerate(level)]
            assert all(w[v] <= delta*w[u] for u in range(4) for v in range(4)
                       if level[u] < level[v])
            weighted = [(u, v, k*w[u]) for (u, v), k in zip(edges, rates)]
            direct = sum(flow*(level[v]-level[u]) for u, v, flow in weighted)
            reg = 0
            for lo, hi in zip(a, a[1:]):
                up = [f for u, v, f in weighted if level[u] <= lo < level[v]]
                down = [f for u, v, f in weighted if level[v] <= lo < level[u]]
                assert not down or (up and min(up) > sum(down))
                reg += (hi-lo)*(sum(up)-sum(down))
                tested += 1
            assert direct == reg >= 0
            cases += 1
            strict += (direct > 0)
    return cases, strict, tested


def minima():
    # 在曲线 (t,t²) 上比较三条仿射分支。消去二次项得到右侧一次系数。
    opts = list(product((-1, 0, 1), (-1, 1), (0, 1)))
    count = ties = 0
    for triple in product(opts, repeat=3):
        def phi(t):
            return min(d+b*t+c*t*t for b, c, d in triple)
        start = phi(0)
        active = [b for b, c, d in triple if d == start]
        def secant(t):
            return (phi(t)-start)/t
        h = F(1, 16)
        assert 2*secant(h/2) - secant(h) == min(active)
        assert 2*secant(-h/2) - secant(-h) == max(active)
        count += 1
        ties += len(active) > 1
    return count, ties


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print("example", example(), "moving exponents", moving_exponents())
    print("graphs, positive sums, cuts", cuts())
    print("minima, ties", minima())

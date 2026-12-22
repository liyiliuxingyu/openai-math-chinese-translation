"""第 298 篇的有限复算。仅检验以下实例和代数步骤，不验证一般定理。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, floor, log


def bounded_samples():
    """引理 2.4。用非均匀稳定集分布检查条件稀疏化、拆分和空集补足。"""
    tests = 0
    for n in range(1, 6):
        vertices = list(range(n))
        edges = list(combinations(vertices, 2))
        for mask in range(1 << len(edges)):
            conflicts = [e for i, e in enumerate(edges) if mask >> i & 1]
            def stable(S):
                return not any(i in S and j in S for i, j in conflicts)
            sets = [S for k in range(n+1) for S in combinations(vertices, k) if stable(S)]
            weight = {S: 1+sum(S)+len(S)**2 for S in sets}
            mass = sum(weight.values())
            marg = [F(sum(w for S, w in weight.items() if i in S), mass) for i in vertices]
            for scale in [1, F(5, 4)]:
                r = scale/min(marg)
                M = ceil(n/r)
                retain = [1/(r*p) for p in marg]
                sample = Counter()
                for S, w in weight.items():
                    for choice in product((0, 1), repeat=len(S)):
                        T = tuple(i for i, bit in zip(S, choice) if bit)
                        p = F(w, mass)
                        for i in S:
                            p *= retain[i] if i in T else 1-retain[i]
                        for j in range(0, len(T), M):
                            sample[T[j:j+M]] += p
                assert sum(sample.values()) <= 1+n/(r*M) <= 2
                sample[()] += 2-sum(sample.values())
                law = {T: p/2 for T, p in sample.items()}
                assert sum(law.values()) == 1
                assert all(stable(T) and len(T) <= M and p >= 0 for T, p in law.items())
                for v in vertices:
                    assert sum(p for T, p in law.items() if v in T) == 1/(2*r)
                tests += 1
    print("稳定集抽样及拆分", tests)


def parameters():
    """第 3 节中部分取整界。避开接近整数的浮点对数，按有理数复算 (6)、(7)、(10)。"""
    tests = 0
    for gamma in (1, 3, 1000):
        D, Q = 10**6 * gamma, 401**2
        B = 16
        while 2**(B//4) < max(2000*(D+1), 10**4*Q**2):
            B += 4
        for t in (10**4, 10**6, 10**12, 10**25):
            for r in [F(t, 8), F(2*t, 3), F(t), F(7*t, 3), F(4*t)]:
                y = max(F(1), t/r)
                x = floor(r/200)
                q, k = ceil(F(t, x))**2, ceil(D*t*y)
                assert 1 <= y <= log(t) and t/y <= r <= 4*t/y
                assert x >= r/400 and q <= Q*y**2 and x*q <= 403*t*y
                assert D*t*y <= k <= (D+1)*t*y
                assert k >= r and 128*x*q < k and k//32 >= gamma*(2*x*q)
                p_bound = (2*y)**(-B//4)
                assert 2*k*p_bound <= r/1000 and q*q*p_bound <= F(1, 10000)
                b = ceil(F(t, x))
                assert b+b*(b-1)//2 <= q
                tests += 1
    print("标号分块和接口数的界", tests)


def bins():
    """第 3.4 小节。穷举全局分箱，独立核算遗漏事件及并集界。"""
    tests = 0
    for boxes in (2, 3, 4, 5):
        for size in range(1, 6):
            hist = Counter(frozenset(z) for z in product(range(boxes), repeat=size))
            for u in range(1, boxes+1):
                block = set(range(u))
                subset = set(range(ceil(u/2)))
                missed = sum(c for S, c in hist.items() if S.isdisjoint(subset))
                fail = sum(c for S, c in hist.items() if 2*len(S & block) < u)
                assert missed == (boxes-len(subset))**size
                assert F(missed, boxes**size) <= (1-F(u, 2*boxes))**size
                assert fail <= 2**u*missed
                tests += 1
    for m in range(101):
        assert sum(F(j+1, 2**j) for j in range(m+1)) == 4-F(m+3, 2**m)
    print("颜色分箱", tests, "有限级数", 101)


if __name__ == "__main__":
    bounded_samples()
    parameters()
    bins()


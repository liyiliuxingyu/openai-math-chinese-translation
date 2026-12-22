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


def neighborhood_sets():
    """引理 4.4。用边收缩递推求团子式数，遍历外部顶点的所有处理顺序。"""
    from functools import lru_cache
    from itertools import permutations

    @lru_cache(None)
    def hadwiger(n, edges):
        if len(edges) == n*(n-1)//2:
            return n
        # 也要允许删点，特别是收缩后仍有其他连通分量或孤立顶点的情形。
        h = 1
        for u in range(n):
            E = frozenset((i-(i > u), j-(j > u)) for i, j in edges if u not in (i, j))
            h = max(h, hadwiger(n-1, E))
        for x, y in edges:
            a = list(range(n))
            a[y] = x
            for i in range(y+1, n):
                a[i] -= 1
            E = frozenset(tuple(sorted((a[i], a[j]))) for i, j in edges if a[i] != a[j])
            h = max(h, hadwiger(n-1, E))
        return h

    tests = orders = 0
    for n in range(1, 6):
        A = list(combinations(range(n), 2))
        for g in range(1 << len(A)):
            E = frozenset(e for i, e in enumerate(A) if g >> i & 1)
            h = hadwiger(n, E)
            N = [{u for e in E if v in e for u in e if u != v} for v in range(n)]
            for b in range(1 << n):
                X = {v for v in range(n) if b >> v & 1}
                for t in range(h+1, n+2):
                    T = [v for v in range(n) if v not in X and len(X & N[v]) >= t]
                    assert len(T) <= len(X)*(len(X)-1)//2
                    tests += 1
                    if T:
                        for order in permutations(T):
                            used = set()
                            for v in order:
                                available = set(combinations(sorted(X & N[v]), 2))-used
                                assert available
                                used.add(min(available))
                            assert len(used) == len(T)
                            orders += 1
    print("外部邻域界", tests, "非空时的分配次序", orders)


def budgets():
    """式 (15)–(17) 中的代价与引理 4.5 中的二项尾概率。"""
    from math import comb, exp
    tests = tails = 0
    for k in range(1, 10):
        for w1 in range(2*k*k+1):
            for w2 in range(min(w1, 2*k*k-w1)+1):
                assert w2 <= k*k
                for z in range(k):
                    assert k*z+w2 < 2*k*k
                    for a in range(w2//k+1):
                        wz = 2*k*k-w1-w2
                        assert w1+wz+z*a <= 2*k*k-w2+z*a <= 2*k*k
                        assert k-1+a <= 3*k-1 and (3*k-1)+2*k < 6*k
                        tests += 1
    for L, d, t, s in product((1, 3, 6), (0, 1, 4), (2, 3, 5), (0, 1, 12)):
        u = s+(4*L+d+5)*t
        mu = 2*L*t
        assert u-(4*L+1)*t-d*t == s+4*t
        mass = [comb(u, j)*mu**j*(u-mu)**(u-j) for j in range(u+1)]
        assert sum(mass) == u**u
        left = F(sum(mass[:L*t]), u**u)
        right = F(sum(mass[4*L*t+1:]), u**u)
        assert left < exp(-(1-log(2))*mu/2)
        assert right < exp(-(2*log(2)-1)*mu)
        tails += 1
    print("预算上界", tests, "双侧尾界", tails)


def loss():
    """第 5 节。以实际合并端点、去环并重边的结果核对式 (26) 及两条局部估计。"""
    tests = extra = subsets = 0
    for n in range(1, 6):
        V = set(range(n))
        A = list(combinations(range(n), 2))
        for g in range(1 << len(A)):
            E = [e for i, e in enumerate(A) if g >> i & 1]
            adj = [{w for e in E if v in e for w in e if w != v} for v in V]

            def contracted(U):
                image = [-1 if v in U else v for v in range(n)]
                return len({tuple(sorted((image[x], image[y]))) for x, y in E
                            if image[x] != image[y]})

            for m in range(1, 1 << n):
                H = {v for v in V if m >> v & 1}
                reached = {min(H)}
                while True:
                    new = (set.union(*(adj[v] for v in reached)) & H)-reached
                    if not new:
                        break
                    reached |= new
                if H != reached:
                    continue
                N = set.union(*(adj[v] for v in H))-H
                internal = sum(x in H and y in H for x, y in E)
                L = len(E)-contracted(H)
                assert L == internal+sum(len(adj[w] & H)-1 for w in N)
                tests += 1
                for w in N:
                    assert contracted(H)-contracted(H | {w}) == 1+len(adj[w] & N)
                    extra += 1
                # S 在 H 并 N 之外的部分不影响 H 中顶点的度数。
                for k in range(len(N)+1):
                    for W in combinations(N, k):
                        S = H | set(W)
                        a = sum(len(adj[v] & S) for v in H)
                        assert a-k == 2*internal+sum(len(adj[w] & H)-1 for w in W)
                        assert a-k <= 2*L
                        subsets += 1
    print("连通集收缩", tests, "单点扩充", extra, "保留邻点子集", subsets)


def packing():
    """引理 6.1、6.8。枚举路径系，允许路径先在内部经过源点和目标。"""
    nonempty = single = double = cuts = 0
    for n in range(2, 6):
        V = set(range(n))
        pairs = list(combinations(range(n), 2))
        for g in range(1 << len(pairs)):
            E = [e for i, e in enumerate(pairs) if g >> i & 1]
            adj = [{w for e in E if v in e for w in e if w != v} for v in V]

            def paths(p):
                yield p
                for v in adj[p[-1]]-set(p):
                    yield from paths(p+(v,))

            allpaths = [p for v in V for p in paths((v,)) if len(p) > 1]
            for a in range(1, n):
                for b in range(1, n-a+1):
                    # 每种基数取一对标准集合。图有标号，重标号可给出其他位置。
                    A, B = set(range(a)), set(range(a, a+b))
                    candidates = [p for p in allpaths if p[0] in A and p[-1] in B]
                    cap = next(k for k in range(min(a, b)+1)
                               if any(all(set(p).intersection(X) for p in candidates)
                                      for X in combinations(V, k)))
                    cuts += 1
                    for both in (False, True):
                        if both and 2*a > b:
                            continue
                        for q in ([2*a] if both else range(1, min(a, b)+1)):
                            best = n+1
                            witnesses = []
                            for family in combinations(candidates, q):
                                length = sum(len(p)-1 for p in family)
                                if length > best:
                                    continue
                                if both and Counter(p[0] for p in family) != {v: 2 for v in A}:
                                    continue
                                U = set().union(*family)
                                if len(U) != length+(a if both else q):
                                    continue
                                if length < best:
                                    best, witnesses = length, []
                                witnesses.append(family)
                            if not both:
                                assert bool(witnesses) == (q <= cap)
                            nonempty += bool(witnesses)
                            for family in witnesses:
                                U = set().union(*family)
                                assert all((A | B).isdisjoint(p[1:-1]) for p in family)
                                assert all(len(adj[v].intersection(p)) <= 3 for v in V-U for p in family)
                                S = U-A if both else U.copy()
                                while S:
                                    v = min(S, key=lambda x: len(adj[x] & S))
                                    assert len(adj[v] & S) <= 2*q
                                    S.remove(v)
                                single += not both
                                double += both
    print("割与路径填充", cuts, "可行规格", nonempty, "最小路径系（第二类、第一类）", single, double)


def recursion():
    """抽查 (33)、(38)–(40)、(46)–(49)、(52)–(55) 所用的整数余量。"""
    count = pairs = schedules = 0
    for m in range(1, 51):
        rounds = [(x, x) for x in range(m)]+list(combinations(range(m), 2))
        assert len(rounds) == m*(m+1)//2
        assert {frozenset(x) for x in rounds} == {frozenset(x) for x in product(range(m), repeat=2)}
        schedules += 1
    for a in range(25, 101):
        B = [set(range(i, a, 3)) for i in range(3)]
        r = 2*ceil(F(a, 3))
        districts = [x | y for x, y in combinations(B, 2)]
        assert 4*r <= 3*a and r < a and 2*a <= 3*r
        assert all(len(J) <= r for J in districts)
        assert all(sum(x in J for J in districts) == 2 for x in range(a))
        for x, y in combinations(range(a), 2):
            assert any({x, y} <= J for J in districts)
            pairs += 1
        for L, gamma, incidence in product((1, 37), (1, 100, 10001), (3204, 5000)):
            # 只代入满足相应算术限制的参数，不假定已达到渐近引理的阈值。
            K0, t = 100000*gamma, 64*a
            D = max(400*incidence, 12800*K0)+1
            cf = 4*L+6*incidence+25
            ch, c0 = cf+6*(K0+1)+2, 4*L+5
            S = max(ch+K0+2, (cf+6*(K0+1)+2)//2, (ch+1+c0+2*D+3)//2)+1
            assert S > ch+K0+2 and 2*S-cf > 6*(K0+1)+2
            assert (2*S-ch-1-c0)*t > (2*D+3)*t > 2*D*t+2
            K = 128*D+15
            assert (K-14)*a > 2*D*t
            c42 = 4*L+42+5
            A = 10+64*(c42+6*K0+2*S)
            Q = max(4*A+18*K, A+64*S)+1
            assert Q*a-7*a-c42*t > 6*K0*t
            r0 = Q*a-10*a-(c42+6*K0)*t
            assert r0 > 3*S*t
            delta = r0-2*S*t-6*K*r-Q*r
            assert delta == Q*(a-r)-A*a-6*K*r
            assert 4*delta >= (Q-4*A-18*K)*a > 0
            assert (Q+6*K)*(a+1) <= 2*(Q+6*K)*a
            count += 1
    print("分块轮次表", schedules, "三块中标号对", pairs, "可分性与递归余量", count)


if __name__ == "__main__":
    bounded_samples()
    parameters()
    bins()
    neighborhood_sets()
    budgets()
    loss()
    packing()
    recursion()


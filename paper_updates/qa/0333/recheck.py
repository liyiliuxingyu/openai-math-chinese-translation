"""第 333 篇的有理数算例。核对局部关系，不验证调整引理或渐近结论。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def subsets(xs):
    return (set(subset) for k in range(len(xs)+1) for subset in combinations(xs, k))


def graph(V, E):
    adj = {u: set() for u in V}
    for u, v in E:
        assert u < v
        adj[u].add(v)
        adj[v].add(u)
    return adj


def prices(V, E, adj, w, x, counts):
    tri = {t for t in combinations(V, 3) if all(u in adj[v] for u, v in combinations(t, 2))}
    if not tri:
        return
    s = {u: sum(w[v] for v in adj[u]) for u in V}
    t = {u: w[u]*sum(w[v]*w[z] for v in adj[u] for z in adj[u] & adj[v]) for u in V}
    mass = sum(x[u]*w[u]*s[u] for u in V)
    assert mass == sum((x[u]+x[v])*w[u]*w[v] for u, v in E)
    assert all(t[u] == 2*sum(prod(w[i] for i in T) for T in tri if u in T) for u in V)
    # 只检验所有顶点都是好顶点时的分层恒等式和边界。这里不假设选定的价格对偶可行。
    levels = {i: max(b for b in (F(1, 2), 1, 2, 4, 8, 16) if b <= x[i]) for i in V}
    assert all(levels[i] <= x[i] < 2*levels[i] for i in V)
    by = {}
    middle = 0
    total = 0
    for b in set(levels.values()):
        q = {i: w[i]*x[i]/b if x[i] >= 2*b else w[i] for i in V}
        keep = {(u, v) for u, v in E if max(x[u], x[v]) >= b and min(x[u], x[v]) < 2*b}
        for u, v in E:
            k = (x[u]+x[v])*w[u]*w[v]/(b*q[u]*q[v])
            assert 0 < k <= 4
            if (u, v) in keep:
                assert k >= 1
                middle += b*q[u]*q[v]*sum(b <= x[j] < 2*b for j in (u, v))
        for T in tri:
            if set(combinations(T, 2)) <= keep:
                assert T not in by and sorted(levels[i] for i in T)[1] == b
                by[T] = b
                term = b*prod(q[i] for i in T)
                total += term
                assert 2*sum(x[i] for i in T)*prod(w[i] for i in T) <= 12*term
    assert by.keys() == tri and middle <= 2*mass
    assert sum(x[i]*t[i] for i in V) <= 12*total
    counts['priced'] += 1
    counts['triangles'] += len(tri)


def walks(counts):
    # 取八面体图，或在它的每个顶点上附加互不相交的两个点，形成一个新三角形。
    for extra in (False, True):
        V = range(18 if extra else 6)
        E = {(u, v) for u, v in combinations(range(6), 2) if u//2 != v//2}
        if extra:
            for u in range(6):
                E.update(combinations([u, 6+2*u, 7+2*u], 2))
        w = {i: F(i%5+1, 8) for i in V}
        N = graph(V, E)
        t = sum(w[u]*w[v]*w[z] for u, v in E for z in N[u] & N[v] if z > v)
        mass = 0
        for u in V:
            A = sorted(N[u])
            c = {v: sum(w[z] for z in N[v] & N[u]) for v in A}
            h = sum(w[v]*c[v] for v in A)
            pi = {v: w[v]*c[v]/h for v in A}
            mu = {v: w[u]*w[v]*c[v]/(6*t) for v in A}
            mass += sum(mu.values())
            P = {(v, z): w[z]/c[v] if z in N[v] else F(0) for v in A for z in A}
            Q = {(v, z): (P[v, z]+int(v == z))/2 for v, z in P}
            K = P.copy()
            for j in range(9):
                for v in A:
                    assert mu[v] == pi[v]*sum(mu.values())
                    assert sum(K[v, z] for z in A) == 1
                    for z in A:
                        assert pi[v]*K[v, z] == pi[z]*K[z, v]
                        assert 0 <= K[v, z] <= 8*w[z]
                        if j == 0 and z in N[v]:
                            assert mu[v]*K[v, z] == w[u]*w[v]*w[z]/(6*t)
                    counts['rows'] += 1
                K = {(v, z): sum(K[v, a]*Q[a, z] for a in A) for v, z in P}
        assert mass == 1


def rounds(counts):
    V = range(6)
    lists = [set(range(i, i+2)) for i in (0, 2, 4)]
    w = {i: F(i+2, 32) for i in V}
    pairs = list(combinations(range(3), 2))
    for bits in product(range(2), repeat=3):
        E = {(2*u+i, 2*v+(i^b)) for (u, v), b in zip(pairs, bits) for i in range(2)}
        N = graph(V, E)
        assert all(len(N[i] & L) <= 1 for L in lists for i in V)
        # 穷举激活集。顶点编号代表一个列表，列表项编号代表 H 的顶点。
        tau = F(1, 8)
        p = {u: tau*w[u] for u in V}
        expected = 0
        norm = 0
        for A in subsets(V):
            probability = prod(p[u] if u in A else 1-p[u] for u in V)
            norm += probability
            success = {u for u in A if not A & N[u]}
            X = {(i, j) for i, j in E if i in A and j in A}
            expected += probability*len(X)
            positive = {i for i in V if not N[i] & A}
            chosen = {min(L & success) for L in lists if L & success}
            assert chosen <= positive and all(not N[i] & chosen for i in positive)
            assert len(chosen) == sum(bool(L & success) for L in lists)
            for v, L in enumerate(lists):
                # 本例的原图为 K_3，v 的每一条邻边贡献 D_vu。
                Xv = {(i, j) for i, j in X if i not in L or j not in L}
                lost = [T for T in lists if T != L and T & A and not T & chosen]
                assert len(lost) <= 2*len(Xv)
                before = sum(w[i]*w[j] for i in L for j in N[i])
                after = sum(w[i]*w[j] for i in L-A for j in N[i]-A)
                debit = (sum(w[i]*w[j] for i in L & A for j in N[i])
                         + sum(w[i]*w[j] for i in L-A for j in N[i] & A))
                assert before-after == debit
                counts['trims'] += 1
            counts['activations'] += 1
        assert norm == 1 and expected == sum(p[i]*p[j] for i, j in E)
        # 每个非零一阶事件恰有一个指示变量取值为一。分别列出激活、乘子、舍弃。
        s = {i: sum(w[u] for u in N[i]) for i in V}
        rate = F(3, 16)
        m = {i: [2, F(1, 2), 1][i%3] for i in V}
        drop = {i: F(1, 32)*(i+1) for i in V}
        events = [(w[u], {i: int(u not in N[i]) for i in V}) for u in V]
        events += [(rate, m)]
        events += [(drop[u], {i: int(i != u) for i in V}) for u in V]
        for i in V:
            compensation = s[i]+rate*(1-m[i])
            assert compensation+sum(a*(M[i]-1) for a, M in events) == -drop[i]
        for i, j in E:
            direct = sum(a*(M[i]-1)*(M[j]-1) for a, M in events)
            common = sum(w[u] for u in N[i] & N[j])
            assert direct == common+rate*(m[i]-1)*(m[j]-1)
            counts['edge_moments'] += 1


def main():
    counts = Counter()
    V = range(5)
    w = {i: F(i+1, 16) for i in V}
    for E in subsets(list(combinations(V, 2))):
        if any(set(combinations(T, 2)) <= E for T in combinations(V, 4)):
            continue
        counts['graphs'] += 1
        N = graph(V, E)
        for x in ((F(1, 2), 2, 1, 8, 16), (1, 1, 1, 1, 1), (7, 4, 2, 3, F(3, 4))):
            prices(V, E, N, w, x, counts)
    walks(counts)
    rounds(counts)
    assert counts['activations'] == 512 and counts['trims'] == 1536
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    main()

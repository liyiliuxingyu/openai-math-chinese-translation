"""第 337 篇的有限复算。所有比较均为整数或有理数等式及不等式。"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb


def edge_list(n):
    return [frozenset(e) for e in combinations(range(n), 2)]


def masks(r):
    return [1 << i for i in range(r)]


def graph_orbits(n):
    edges = edge_list(n)
    remaining = set(range(1 << len(edges)))
    groups = []
    while remaining:
        x = min(remaining)
        group = set()
        for pi in permutations(range(n)):
            group.add(sum(1 << edges.index(frozenset(pi[u] for u in e))
                          for i, e in enumerate(edges) if x >> i & 1))
        assert group <= remaining
        groups.append(sorted(group))
        remaining -= group
    return groups


def fw(f, a, b):
    # 取 p=a/(a+b)，把 E[f prod((a+b)x_i-a)] 乘以 (a+b)^r。
    g = list(f)
    assert len(g) == 1 << (len(g).bit_length()-1)
    for i in masks(len(g).bit_length()-1):
        for j in range(len(g)):
            if j & i:
                u, v = g[j-i], g[j]
                g[j-i], g[j] = b*u+a*v, a*b*(v-u)
    return g


def pivot(f, a, b):
    r = len(f).bit_length()-1
    return [sum(a**x.bit_count()*b**(r-1-x.bit_count()) for x in range(len(f))
                if not x & i and f[x] != f[x | i]) for i in masks(r)]


def all_properties(c):
    # 四顶点图的所有置换不变性质，包括非单调的和常值的。
    # 固定二元块时外部恰有一条边。这里只检验适用于任意自由集的平均恒等式。
    G = graph_orbits(4)
    assert len(G) == 11
    bits = masks(6)
    for a, b in ((1, 3), (1, 1), (3, 1)):
        h = a+b
        for mask in range(1 << len(G)):
            f = [0]*64
            for i, group in enumerate(G):
                for x in group:
                    f[x] = (mask >> i) & 1
            j = pivot(f, a, b)
            assert len(set(j)) == 1
            g = fw(f, a, b)
            mu = Q(g[0], h**6)
            mass = [Q(z*z, h**12*(a*b)**S.bit_count()) for S, z in enumerate(g)]
            assert sum(mass) == mu
            assert sum(mass[1:]) == mu*(1-mu)
            assert sum(S.bit_count()*v for S, v in enumerate(mass)) == Q(a*b*sum(j), h**7)
            if all(f[x] <= f[x | i] for x in range(64) for i in bits):
                # 直接微分每个带标号图的概率，再与总关键影响度比较。
                derivative = sum((x.bit_count()*h-6*a)*a**x.bit_count()*b**(6-x.bit_count())
                                 for x in range(64) if f[x])
                assert derivative == a*b*sum(j)
                c['increasing_with_bias'] += 1
            for q, i in enumerate(bits):
                idx = [x for x in range(64) if not x & i]
                lo, hi = [f[x] for x in idx], [f[x | i] for x in idx]
                j0, j1 = pivot(lo, a, b), pivot(hi, a, b)
                assert [b*u+a*v for u, v in zip(j0, j1)] == j[:q]+j[q+1:]
                c['conditional_pivots'] += 5
                l, r = fw(lo, a, b), fw(hi, a, b)
                for x, u, v in zip(idx, l, r):
                    assert a*b*h*(b*u*u+a*v*v) == a*b*g[x]**2+g[x | i]**2
                    c['restriction_coefficients'] += 1
            c['functions_with_bias'] += 1


def incident_orbits(c):
    # 五顶点、块大小为三，在每个同构类的示性函数上另验所有条件影响度。
    edges = edge_list(5)
    G = graph_orbits(5)
    assert len(G) == 34
    for group in G:
        f = [int(x in group) for x in range(1 << 10)]
        for B in map(set, combinations(range(5), 3)):
            H = next(1 << i for i, e in enumerate(edges) if not e & B)
            free = [e for e in edges if e & B]
            for y in (0, H):
                restricted = [f[x | y] for x in range(1 << 10) if not x & H]
                for a, b in ((1, 3), (1, 1), (3, 1)):
                    w = pivot(restricted, a, b)
                    for v in [set(), *({t} for t in range(5) if t not in B)]:
                        vals = [j for j, e in zip(w, free) if e-B == v]
                        assert len(vals) == 3 and len(set(vals)) == 1
                        assert 3*vals[0] <= sum(w)
                        c['conditional_orbits'] += 1


def blocks(c):
    # 把最初六个顶点上的支撑嵌入大顶点集，以精确组合数保留块的重数。
    n, m = 4096, 64
    total = comb(n, m)
    groups = [(set(T), comb(n-6, m-i)) for i in range(7) for T in combinations(range(6), i)]
    assert sum(w for T, w in groups) == total
    edges = edge_list(6)
    for mask in range(1, 1 << len(edges)):
        S = [e for j, e in enumerate(edges) if mask >> j & 1]
        V = set().union(*S)
        deg = {u: sum(u in e for e in S) for u in V}
        u = min(deg, key=deg.get)
        assert 1 <= deg[u]**2 <= 2*len(S)
        z = 0
        for T, w in groups:
            if T & V == {u}:
                assert sum(bool(e & T) for e in S) == deg[u]
                z += w
        assert z == comb(n-len(V), m-1)
        assert z >= Q(total*m, n)*(1-Q((len(V)-1)*(m-1), n-1)) >= Q(total*m, 2*n)
        c['supports'] += 1
        if deg[u] > 1:
            c['multiple_free_edges'] += 1


if __name__ == '__main__':
    c = Counter()
    all_properties(c)
    incident_orbits(c)
    blocks(c)
    assert c['functions_with_bias'] == 6144
    assert c['restriction_coefficients'] == 6144*6*32
    assert c['supports'] == 32767
    print(dict(sorted(c.items())))

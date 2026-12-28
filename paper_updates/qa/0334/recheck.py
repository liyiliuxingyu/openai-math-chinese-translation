"""第 334 篇中若干恒等式、递归和有限分布的独立有理数复算。

不使用论文源文件或随文程序。这里不验证极值的存在性、熵估计或一般定理。
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def subsets(items):
    return (set(S) for k in range(len(items)+1) for S in combinations(items, k))


def mass(E, w):
    return sum(w[u]*w[v] for u, v in E)


def induced(E, A):
    return {(u, v) for u, v in E if u in A and v in A}


def graph(V, E):
    N = {u: set() for u in V}
    for u, v in E:
        assert u < v
        N[u].add(v)
        N[v].add(u)
    return N


def triangles(V, E):
    return {a for a in combinations(sorted(V), 3) if set(combinations(a, 2)) <= E}


def multiplier(V, E, w, r, eps, counter):
    """直接构造第 2 节所述的有限联合分布，不利用各顶点边缘分布的独立性。"""
    s = sum(w[v] for v in V)
    N = graph(V, E)
    R = set(V)
    pieces = []
    if r == 2:
        assert not E
    else:
        while R:
            u = min(R, key=lambda v: (-sum(w[i] for i in N[v] & R), v))
            A = N[u] & R
            if sum(w[v] for v in A) <= eps*s/4:
                break
            pieces.append(A)
            R -= A
    if not pieces:
        law = [(F(1), dict.fromkeys(V, F(1)))]
    else:
        assert 8/eps*bound(r-1, eps/4) == bound(r, eps)
        law = [(F(1, 2), {v: F(2*int(v in R)) for v in V})]
        b = sum(w[v] for v in V-R)
        for A in pieces:
            p = sum(w[v] for v in A)/(2*b)
            assert p > eps/8
            for a, m in multiplier(A, induced(E, A), w, r-1, eps/4, counter):
                law.append((p*a, {i: m.get(i, F(0))/p for i in V}))
    assert sum(p for p, m in law) == 1
    assert all(sum(p*m[i] for p, m in law) == 1 for i in V)
    assert all(0 <= v <= bound(r, eps) for _, m in law for v in m.values())
    assert sum(p*mass(E, {v: w[v]*m[v] for v in V}) for p, m in law) <= eps*s*s
    counter['distributions'] += 1
    return law


def bound(r, eps):
    return 2**(r*(r-2))/eps**(r-2)


def graph_checks(c):
    V = set(range(4))
    w = {i: F(i+1, 8) for i in V}
    W = sum(w.values())
    for E in subsets(list(combinations(sorted(V), 2))):
        N = graph(V, E)
        T = triangles(V, E)
        r = 2 if not E else 3 if not T else 4 if len(E) < 6 else 5
        assert all(not set(combinations(t, 2)) <= E for t in combinations(sorted(V), r))
        for eps in (F(1, 2), F(1, 7)):
            multiplier(V, E, w, r, eps, c)
        c['graphs'] += 1
        # 第 3 节三角形的两种计数及第 6 节闭邻域删除的加权平均。
        s = {i: sum(w[v] for v in N[i]) for i in V}
        t = sum(prod(w[i] for i in tri) for tri in T)
        h = {i: sum(w[v]*sum(w[z] for z in N[i] & N[v]) for v in N[i]) for i in V}
        assert all(h[i] == 2*mass(induced(E, N[i]), w) for i in V)
        assert 6*t == sum(w[i]*h[i] for i in V)
        assert 3*t == sum(w[i]*w[j]*sum(w[u] for u in N[i] & N[j]) for i, j in E)
        A = {v: {v} | N[v] for v in V}
        avg = sum(w[v]*(sum(w[i] for i in A[v])+mass(induced(E, A[v]), w)) for v in V)/W
        rhs = (sum(w[v]**2*(1+s[v]) for v in V)+2*mass(E, w)+3*t)/W
        assert avg == rhs
        # 对同一张图依次删除当前公共邻域过轻的边，每个被破坏的三角形只计入一次。
        for tau in (F(1, 4), F(1, 2), F(7, 8)):
            left = E.copy()
            loss = 0
            while True:
                adj = graph(V, left)
                small = {(u, v): sum(w[z] for z in adj[u] & adj[v]) for u, v in left}
                bad = [e for e in small if small[e] < tau]
                if not bad:
                    break
                i, j = min(bad)
                loss += w[i]*w[j]*small[i, j]
                left.remove((i, j))
            assert loss <= tau*mass(E, w)
            assert loss == sum(prod(w[i] for i in tri) for tri in T-triangles(V, left))
            c['peelings'] += 1


def split_checks(c):
    # 在四阶团上穷举每个关联的二元标号，检查投影、原像唯一性及三角形保留条件。
    V = list(range(4))
    E = list(combinations(V, 2))
    incidences = [(i, j) for i in V for j in V if i != j]
    w = {i: i+2 for i in V}
    for bits in product(range(2), repeat=len(incidences)):
        label = dict(zip(incidences, bits))
        new = {((u, label[u, v]), (v, label[v, u])) for u, v in E}
        copies = {i for e in new for i in e}
        lifted = {i: w[i[0]] for i in copies}
        assert mass(new, lifted) == mass(E, w)
        assert len(new) == len({(i[0], j[0]) for i, j in new}) == len(E)
        wanted = {t for t in combinations(V, 3) if all(
            len({label[i, j] for j in t if j != i}) == 1 for i in t)}
        tri = triangles(copies, new)
        assert {tuple(i[0] for i in t) for t in tri} == wanted
        assert len(tri) == len(wanted)
        assert sum(prod(lifted[i] for i in t) for t in tri) == sum(prod(w[i] for i in t) for t in wanted)
        c['splittings'] += 1
        c['survivors'] += len(tri)
    # 单独对一个非平凡分裂，穷举可重叠的集合对，定向计数。
    A = {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)}
    D = {((i, j % 2 if i == 0 else 0), (j, 0)) for i, j in E}
    assert {i for e in D for i in e} == A
    for S, R in product(subsets(sorted(A)), repeat=2):
        S0, R0 = {i[0] for i in S}, {i[0] for i in R}
        crossed = sum(w[i[0]]*w[j[0]] for i in S for j in R if (i, j) in D or (j, i) in D)
        old = sum(w[i]*w[j] for i in S0 for j in R0 if i != j)
        assert crossed <= old
        c['cross_pairs'] += 1


def shared(c):
    # §5 的共同候选取三个标号。以六个等长小区间精确积分共同的均匀标记。
    J = range(3)
    laws = [a for a in product(range(7), repeat=3) if sum(a) == 6]
    for p, q in product(laws, repeat=2):
        joint = defaultdict(F)
        for z, u in product(J, range(1, 7)):
            if u <= min(p[z], q[z]):
                joint[z, z] += 1
            elif u <= p[z]:
                for j in J:
                    joint[z, j] += F(q[j], 6)
            elif u <= q[z]:
                for i in J:
                    joint[i, z] += F(p[i], 6)
        norm = sum(joint.values())
        dist = F(sum(abs(a-b) for a, b in zip(p, q)), 12)
        assert norm == 6*(1+dist)
        assert all(sum(joint[i, j] for j in J) == norm*F(p[i], 6) for i in J)
        assert all(sum(joint[i, j] for i in J) == norm*F(q[j], 6) for j in J)
        disagree = sum(v for (i, j), v in joint.items() if i != j)/norm
        assert disagree <= 2*dist/(1+dist) <= 2*dist
        c['couplings'] += 1


if __name__ == '__main__':
    result = Counter()
    graph_checks(result)
    split_checks(result)
    shared(result)
    assert result['graphs'] == 64 and result['splittings'] == 4096 and result['couplings'] == 784
    print(dict(sorted(result.items())))

"""第 252 篇的有限情形核算。译者另编，只使用整数及有理数。"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, gcd, lcm


def zero(m):
    return [[0] * m for _ in range(m)]


def add(A, B, factor=1):
    for a, b in zip(A, B):
        for j, x in enumerate(b):
            if x:
                a[j] += factor * x
    return A


def product(A, B):
    C = zero(len(A))
    for a, c in zip(A, C):
        for k, x in enumerate(a):
            if x:
                for j, y in enumerate(B[k]):
                    if y:
                        c[j] += x * y
    return C


def check_psd(A):
    """清分母后逐次计算 Schur 补的正倍数。零对角元必须对应零行。"""
    m = len(A)
    assert A == list(map(list, zip(*A)))
    scale = lcm(*(v.denominator for row in A for v in row))
    M = [[int(v * scale) for v in row] for row in A]
    for k in range(m):
        pivot = M[k][k]
        assert pivot >= 0
        if not pivot:
            assert not any(M[k][k:])
            continue
        factor = 0
        for i in range(k+1, m):
            for j in range(i, m):
                v = pivot * M[i][j] - M[k][i] * M[k][j]
                M[i][j] = v
                factor = gcd(factor, v)
        if factor > 1:
            for i in range(k+1, m):
                for j in range(i, m):
                    M[i][j] //= factor


def project(A, group, values, scale=1):
    """累加一条纤维上的中心化一维投影。"""
    centered = [len(group)*x - sum(values) for x in values]
    norm = sum(x*x for x in centered)
    if norm:
        for i, x in zip(group, centered):
            for j, y in zip(group, centered):
                A[i][j] += Fraction(scale*x*y, norm)


def slice_tests(stats):
    for n in range(8):
        for q in range(n+1):
            states = [frozenset(s) for s in combinations(range(n), q)]
            lookup = {s: i for i, s in enumerate(states)}
            m = len(states)
            B = zero(m)
            for i, j in combinations(range(n), 2):
                same = [int((i in s) == (j in s)) for s in states]
                project(B, range(m), same, -1)
                for k, s in enumerate(states):
                    if not same[k]:
                        B[k][k] += Fraction(1, 2)
                        B[k][lookup[s ^ {i, j}]] -= Fraction(1, 2)
            check_psd(B)
            stats["slices"] += 1


def exact_sampler(L, stats):
    """四顶点时用正文的实际步数，核对整行分布和修正权重。"""
    m, n = len(L), 4
    q = 12 * comb(n, 4)
    B = comb(n, 2)
    D = 4*B + 10
    t = 24*n*n*comb(n, 4)*(B + 2*D + 2)
    A = add([[q*int(i == j) for i in range(m)] for j in range(m)], L, -1)
    assert all(min(row) >= 0 and sum(row) == q for row in A)
    if m == 1:
        assert A == [[q]]
        stats["singletons"] += 1
        return
    X = [[int(i == j) for i in range(m)] for j in range(m)]
    Q = q**t
    while t:
        if t % 2:
            X = product(X, A)
        t //= 2
        if t:
            A = product(A, A)
    for row in X:
        assert sum(row) == Q
        w = [(1 << D)*Q - m*((1 << D)-1)*v for v in row]
        assert min(w) >= 0 and sum(w) == m*Q
        assert all(m*((1 << D)-1)*a + b == (1 << D)*Q for a, b in zip(row, w))
        stats["correction_rows"] += 1


def local_tests(n, states, pairs, edge, L, stats):
    """对小的度向量类检查条件期望、交换子项及平方展开。"""
    m = len(states)
    if m == 1:
        return
    idx = {s: i for i, s in enumerate(states)}
    h, groups = {}, {}
    H = zero(m)
    for a in pairs:
        groups[a] = defaultdict(list)
        P = zero(m)
        for i, s in enumerate(states):
            # 度向量固定，去掉两端点后的边集及两端点间的边决定所有外部计数。
            fixed = edge[a] | sum(edge[b] for b in pairs if set(a).isdisjoint(b))
            groups[a][s & fixed].append(i)
            P[i][i] = 1
        for block in groups[a].values():
            for i in block:
                for j in block:
                    P[i][j] -= Fraction(1, len(block))
        assert product(P, P) == P
        h[a] = P
        add(H, P)
    H2 = product(H, H)
    check_psd(add(product(H, H), H, -1))
    check_psd(add(add(zero(m), L, 2*n*n), H, -1))
    stats["operator_spaces"] += 1
    expansion = add(zero(m), H, 3-n)
    for T in combinations(range(n), 3):
        outside = [v for v in range(n) if v not in T]
        fixed = sum(edge[i, j] for i, j in combinations(outside, 2))
        cells = defaultdict(set)
        byrow = {a: defaultdict(list) for a in combinations(T, 2)}
        for u, graph in enumerate(states):
            e = sum(bool(graph & edge[a]) for a in combinations(T, 2))
            cols = tuple(sum(bool(graph & edge[i, v]) for i in T) for v in outside)
            cell = (graph & fixed, cols, e)
            rows = {}
            for i in T:
                a = tuple(v for v in T if v != i)
                si = sum(bool(graph & edge[i, v]) for v in a)
                row = tuple(int(bool(graph & edge[i, v])) for v in outside)
                if e in (1, 2):
                    row += (si + 1 - e,)
                    assert row[-1] in (0, 1)
                degree = sum(bool(graph & edge[i, v]) for v in range(n) if v != i)
                assert sum(row) == degree - max(e-1, 0)
                rows[i] = row
                byrow[a][cell, row].append(u)
            if e in (1, 2):
                assert sum(row[-1] for row in rows.values()) == 3 - e
            encoding = tuple(rows.values())
            assert encoding not in cells[cell]
            cells[cell].add(encoding)
            stats["encodings"] += 1
        for a, partition in byrow.items():
            assert sorted(partition.values()) == sorted(groups[a].values())
        HT = zero(m)
        for a in combinations(T, 2):
            add(HT, h[a])
        square = product(HT, HT)
        check_psd(add(add(zero(m), square), HT, -1))
        add(expansion, square)
        stats["triples"] += 1
    D = zero(m)
    for a, b in combinations(pairs, 2):
        if not set(a).isdisjoint(b):
            continue
        # 两种次序均计入 D。六顶点正则序列另只取一个代表核对局部不等式。
        ab = product(h[a], h[b])
        both = add(ab, list(map(list, zip(*ab))))
        add(D, both)
        if n == 6 and (a, b) != ((0, 1), (2, 3)):
            continue
        cross = sum(edge[i, j] for i in a for j in b)
        for k, s in enumerate(states):
            if s ^ cross in idx:
                both[k][k] -= 1
                both[k][idx[s ^ cross]] += 1
        for c, (u, v) in ((a, b), (b, a)):
            for block in groups[c].values():
                s = states[block[0]]
                if all(sum(bool(s & edge[x, y]) for x in c) == 1 for y in (u, v)):
                    values = [int(bool(states[i] & edge[c[0], u]) == bool(states[i] & edge[c[0], v]))
                              for i in block]
                    project(both, block, values)
        check_psd(both)
        stats["interactions"] += 1
    assert add(expansion, D) == H2
    check_psd(D)


def graphs(n, stats):
    V = range(n)
    pairs = list(combinations(V, 2))
    edge = {p: 1 << k for k, p in enumerate(pairs)}
    edge.update({(j, i): edge[i, j] for i, j in pairs})
    incident = [sum(edge[i, j] for j in V if j != i) for i in V]
    classes = defaultdict(list)
    for s in range(1 << len(pairs)):
        classes[tuple((s & f).bit_count() for f in incident)].append(s)
    proposals = []
    for i, j, k, l in combinations(V, 4):
        matchings = (edge[i, j] | edge[k, l], edge[i, k] | edge[j, l], edge[i, l] | edge[j, k])
        proposals.extend(permutations(matchings, 2))
    assert len(proposals) == 6*comb(n, 4)
    for d, states in classes.items():
        adj = {}
        for s in states:
            neighbors = [s ^ x ^ y for x, y in proposals if s & x == x and not s & y]
            assert len(neighbors) == len(set(neighbors))
            # 独立地按单邻顶点的分配互换枚举。
            trades = Counter()
            for i, j in pairs:
                left, right = [], []
                for k in V:
                    if k in (i, j):
                        continue
                    u, v = bool(s & edge[i, k]), bool(s & edge[j, k])
                    if u != v:
                        (left if u else right).append(edge[i, k] | edge[j, k])
                for u in left:
                    for v in right:
                        trades[s ^ u ^ v] += 1
            assert trades == Counter({x: 2 for x in neighbors})
            adj[s] = set(neighbors)
            stats["graphs"] += 1
            stats["moves"] += len(neighbors)
        assert all(s in adj[t] for s in adj for t in adj[s])
        seen = {states[0]}
        todo = [states[0]]
        while todo:
            for s in adj[todo.pop()] - seen:
                seen.add(s)
                todo.append(s)
        assert seen == set(states)
        stats["labelled_degrees"] += 1
        if n == 4 or n == 5 and d == tuple(sorted(d)) or n == 6 and d == (2,)*6:
            L = [[len(adj[s]) if s == t else -int(t in adj[s]) for t in states] for s in states]
            if n == 4:
                exact_sampler(L, stats)
            local_tests(n, states, pairs, edge, L, stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    stats = Counter()
    for n in range(4, 7):
        graphs(n, stats)
    slice_tests(stats)
    assert (stats["graphs"], stats["slices"], stats["moves"], stats["labelled_degrees"]) == (33856, 36, 186264, 7531)
    assert (stats["operator_spaces"], stats["triples"], stats["interactions"]) == (24, 202, 250)
    assert (stats["singletons"], stats["correction_rows"]) == (46, 18)
    print(dict(stats))

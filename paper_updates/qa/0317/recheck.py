"""第 317 篇的独立有限实例检查。只用标准库，不能代替一般证明。"""

from itertools import combinations, product


def subsets(points):
    seq = tuple(sorted(points))
    for k in range(len(seq) + 1):
        for s in combinations(seq, k):
            yield frozenset(s)


def orientations(n):
    pairs = list(combinations(range(n), 2))
    for directions in product(range(3), repeat=len(pairs)):
        adj = [set() for _ in range(n)]
        for (x, y), v in zip(pairs, directions):
            if v == 1:
                adj[x].add(y)
            elif v == 2:
                adj[y].add(x)
        yield adj


def distances(adj):
    """以广度优先搜索求恰为二的距离，另以两步像减去一步像复核。"""
    second = []
    for v, out in enumerate(adj):
        seen = {v}
        layer = {v}
        for _ in range(2):
            layer = {y for x in layer for y in adj[x]} - seen
            seen.update(layer)
        two = set().union(*(adj[x] for x in out))
        assert v not in two and layer == two - out
        second.append(layer)
    return second


def graphs():
    count = triangle_free = degree_case = 0
    for n in range(1, 6):
        for graph in orientations(n):
            count += 1
            incoming = [{u for u in range(n) if v in graph[u]} for v in range(n)]
            second = distances(graph)
            first_both = [graph[v] | incoming[v] for v in range(n)]
            good = [v for v in range(n) if len(graph[v]) <= len(second[v])]
            assert good
            triangle = any(incoming[v] & second[v] for v in range(n))
            assert triangle == any(x in graph[z] for x in range(n)
                                   for y in graph[x] for z in graph[y])
            if not triangle:
                triangle_free += 1
                for v in range(n):
                    assert second[v].isdisjoint(first_both[v] | {v})
                for v in good:
                    assert n - 1 >= 2 * len(graph[v]) + len(incoming[v])
            if 3 * min(map(len, graph + incoming)) >= n:
                degree_case += 1
                assert triangle
    assert count == sum(3 ** (n * (n - 1) // 2) for n in range(1, 6))
    return count, triangle_free, degree_case


def beta(graph, w, v, s):
    return max([0] + [w[u, s] - w.get((v, s), 0)
                      for u in graph[v] if s in graph[u]])


def weighted():
    """推论 5.1。对弧是否存在与其权重分开判断，包含权为零的弧。"""
    vertex_count = arc_count = normalized = 0
    for n in range(1, 5):
        for graph in orientations(n):
            second = distances(graph)
            arcs = [(v, u) for v in range(n) for u in graph[v]]
            reverse = [{u for u in range(n) if v in graph[u]} for v in range(n)]
            rev_second = distances(reverse)
            assert all((s in second[v]) == (v in rev_second[s])
                       for v in range(n) for s in range(n))
            found = False
            for weights in product(range(3), repeat=n):
                w = {(u, s): weights[s] for u, s in arcs}
                for v in range(n):
                    for s in range(n):
                        assert beta(graph, w, v, s) == (weights[s] if s in second[v] else 0)
                gap = [sum(weights[s] for s in second[v]) - sum(weights[s] for s in graph[v])
                       for v in range(n)]
                assert max(gap) >= 0
                if sum(weights) and min(gap) >= 0:
                    found = True  # 除以正的总质量即可归一化
                vertex_count += 1
            assert found
            normalized += 1
            for ws in product(range(2), repeat=len(arcs)):
                w = dict(zip(arcs, ws))
                assert any(sum(beta(graph, w, v, s) for s in range(n))
                           >= sum(w[v, u] for u in graph[v]) for v in range(n))
                arc_count += 1
    assert arc_count == sum(5 ** (n * (n - 1) // 2) for n in range(1, 5))
    return vertex_count, normalized, arc_count


def tournament():
    count = 0
    for m in range(1, 11):
        xs = range(m)
        adj = [set(range(x + 1, m)) for x in xs]
        for subset in subsets(xs):
            first = set().union(*(adj[x] for x in subset))
            second = set().union(*(adj[x] for x in first))
            assert not subset or first == set(range(min(subset) + 1, m))
            assert len(subset) - len(first) <= 1
            assert second <= first
            assert len(subset) - 2 * len(first) + len(second) <= 1
            count += 1
    return count


def rank(rows):
    """整数初等行变换，按有理数域算秩。"""
    a = [list(row) for row in rows]
    k = 0
    for j in range(len(a[0]) if a else 0):
        pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        for i in range(k + 1, len(a)):
            if a[i][j]:
                a[i] = [x * a[k][j] - y * a[i][j] for x, y in zip(a[i], a[k])]
        k += 1
    return k


def matching(rows):
    """按行穷举，不把同一列分给两个不同的行。"""
    used = {0}
    for row in rows:
        used |= {mask | (1 << j) for mask in used for j, e in enumerate(row)
                 if e and not mask & (1 << j)}
    return max(mask.bit_count() for mask in used)


def coordinates(R, C, relation):
    conflicts = {((p, j), (i, s)) for p, j in R for i, s in C
                 if (p, i) in relation and (s, j) in relation}
    Z = {(i, j) for (_, j), (i, _) in conflicts}
    H = {(p, s) for (p, _), (_, s) in conflicts}
    return conflicts, sorted(Z), sorted(H)


def product_at(left, right, row, col):
    return sum(t * right[k][col] for k, t in enumerate(left[row]))


def prune(R, C, relation):
    """同时核对式 (8)、(10)–(12)、(14) 的有限实例。两族分开编号。"""
    conflicts, Z, H = coordinates(R, C, relation)
    if not conflicts:
        assert not Z and not H
        return 0
    # 两个二阶阵的所有允许子式在相应行列可匹配时均非零
    a = {(x, y): (1, 2, 3, 5)[2 * x + y] for x, y in relation}
    b = {(x, y): (7, 4, 2, 3)[2 * x + y] for x, y in relation}
    L = [[a.get((p, i), 0) if j == v else 0 for p, v in R] for i, j in Z]
    N = [[b.get((s, j), 0) if i == u else 0 for u, j in Z] for i, s in C]
    B = [[b.get((s, j), 0) if p == u else 0 for u, j in R] for p, s in H]
    A = [[a.get((p, i), 0) if s == v else 0 for p, v in H] for i, s in C]
    assert rank(L) == matching(L) and rank(N) == matching(N)
    for j, r in enumerate(R):
        for i, c in enumerate(C):
            val = product_at(N, L, i, j)
            assert val == product_at(A, B, i, j)
            assert bool(val) == ((r, c) in conflicts)
            if val:
                # 某一坐标在整个核上恒为零，当且仅当对应单位行向量在行空间中
                er = [int(l == j) for l in range(len(R))]
                ec = [int(l == i) for l in range(len(C))]
                nt = [list(row) for row in zip(*N)]
                assert rank(B + [er]) == rank(B) or rank(nt + [ec]) == rank(nt)
    aug = [[int((r, c) in conflicts) for c in C] + [row[j] for row in L]
           for j, r in enumerate(R)]
    aug += [[row[i] for row in N] + [0] * len(Z) for i in range(len(Z))]
    size = matching(aug)
    k = size - rank(L) - rank(N)
    assert 0 <= k <= len(H) - rank(A) and size <= len(Z) + len(H)
    isolated_r = set(R) - {r for r, _ in conflicts}
    isolated_c = set(C) - {c for _, c in conflicts}
    for left in subsets(R):
        if not isolated_r <= left:
            continue
        for right in subsets(C):
            if not isolated_c <= right or any(r in left and c in right for r, c in conflicts):
                continue
            covered = {(i, j) for p, j in left for x, i in relation if x == p}
            covered |= {(i, j) for i, s in right for x, j in relation if x == s}
            if len(R) + len(C) - len(left) - len(right) <= len(H) + len(set(Z) - covered):
                return 1
    raise AssertionError((relation, R, C))


def two_points():
    pairs = tuple(product(range(2), repeat=2))
    sets = [tuple(sorted(s)) for s in subsets(pairs)]
    tested = conflict_cases = 0
    for rel, R, C in product(sets, repeat=3):
        conflict_cases += prune(R, C, set(rel))
        tested += 1
    return tested, conflict_cases


def extremal():
    """第 4 节。仅检验不以反例存在为前提的相容性及覆盖结论。"""
    checked = 0
    for graph in orientations(3):
        x = range(3)
        xx = set(product(x, x))
        delta = {(i, i) for i in x}
        rel = {(i, j) for i in x for j in graph[i]}

        def f1(P):
            return {(i, j) for p, j in P for i in graph[p]}

        def f2(Q):
            return {(i, j) for i, s in Q for j in graph[s]}

        choices = [delta | s for s in subsets(xx - delta)]
        for P, Q in product(choices, repeat=2):
            L, N = f1(P), f2(Q)
            if L & N:
                continue
            R, C = xx - f2(N), xx - f1(L)
            conflicts, Z, H = coordinates(R, C, rel)
            assert delta <= R & C and all(r not in delta and c not in delta for r, c in conflicts)
            assert set(Z) == f1(R) & f2(C)
            assert set(H) <= xx - (L | N)
            assert len(H) <= len(xx) - len(L) - len(N)
            checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("orientations, no directed triangle, degree threshold:", graphs())
    print("vertex weights, normalized witnesses, arc weights:", weighted())
    print("transitive tournament subsets:", tournament())
    print("two-point relations and families, with conflicts:", two_points())
    print("compatible pairs:", extremal())

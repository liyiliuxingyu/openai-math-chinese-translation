"""第 257 篇第 7 节的有限例检。只取一个方块和两个位点，不检验一般归约。"""
from collections import defaultdict
from itertools import combinations, product


# 三个块按 A、B、C 编号。方块 C 位于接缝行，其两个水平读数为
# A 的两比特 x 与 B 的单比特 y。另两位是竖直读数。
# C 的合法条件为 x_1 + x_2 + y + u + v = eps（模 2）。
widths = (2, 1, 5)
# 每项给出通道首部的读数坐标。空元组表示零通道。
starts = (((), (0, 1)), ((), (0,)), ((), (0, 1), (2,)))
opposites = ((0, 1, 2, 1), (1, 1, 2, 2))


def order(b, c):
    front = starts[b][c]
    return front + tuple(i for i in range(widths[b]) if i not in front)


def values(b, eps):
    return [z for z in product(range(2), repeat=widths[b]) if b != 2 or sum(z) % 2 == eps]


def add(graph, v, w):
    assert v != w and w not in graph[v] and v not in graph[w]
    graph[v].add(w)
    graph[w].add(v)


def connected_subcubic(graph):
    stack = [next(iter(graph))]
    seen = set()
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            assert 1 <= len(graph[v]) <= 3
            stack.extend(graph[v] - seen)
    assert seen == graph.keys()


def spine(b, c, z):
    return b, "s", c, -1, z


def tree(b, c, u):
    return b, "f", c, len(u), u


def aux(eps):
    g = defaultdict(set)
    for b, w in enumerate(widths):
        anchor = b, "a", 0, -1, ()
        if b:
            add(g, anchor, (b - 1, "a", 0, -1, ()))
        for c, front in enumerate(starts[b]):
            prefixes = set()
            for z in values(b, eps):
                u = tuple(z[i] for i in order(b, c))
                s = spine(b, c, z)
                add(g, s, tree(b, c, u))
                if c:
                    add(g, s, spine(b, c - 1, z))
                prefixes.update(u[:i] for i in range(len(front), w + 1))
            for u in prefixes:
                if len(u) > len(front):
                    add(g, tree(b, c, u), tree(b, c, u[:-1]))
            if not c:
                add(g, anchor, tree(b, c, ()))
    for b, c, d, e in opposites:
        for u in product(range(2), repeat=len(starts[b][c])):
            v, w = tree(b, c, u), tree(d, e, u)
            assert v in g and w in g
            add(g, v, w)
    connected_subcubic(g)
    return g


def walk_tests(g, eps):
    count = 0
    for b, c, d, e in opposites:
        q = len(starts[b][c])
        for x, y in ((b, c), (d, e)):
            assert len(starts[x][y]) == q

        def route(x, y):
            return ([(x, "s", i, -1) for i in range(y + 1)]
                    + [(x, "f", y, i) for i in range(widths[x], q - 1, -1)])

        sorts = route(b, c) + route(d, e)[::-1]
        for z in values(b, eps):
            reached = {spine(b, 0, z)}
            for kind in sorts[1:]:
                reached = {w for v in reached for w in g[v] if w[:-1] == kind}
            for t in values(d, eps):
                equal = all(z[i] == t[j] for i, j in zip(starts[b][c], starts[d][e]))
                assert (spine(d, 0, t) in reached) == equal
                count += 1
    return count


def replace(g, colors, reverse):
    # 每个顶点的三个端口分别用 0、1、2 作下标。
    # 距离 -1 表示三角形顶点，0 表示连接点，正数表示专属路径上的距离。
    ports = {v: sorted(g[v], reverse=reverse) for v in g}
    graph = defaultdict(set)
    for v in g:
        for i in range(3):
            add(graph, (v, i, -1), (v, (i + 1) % 3, -1))
            for j in range(colors[v[:-1]] + 1):
                add(graph, (v, i, j - 1), (v, i, j))
        for i, w in enumerate(ports[v]):
            if v < w:
                add(graph, (v, i, 0), (w, ports[w].index(v), 0))
    assert len(graph) == sum(6 + 3 * colors[v[:-1]] for v in g)
    connected_subcubic(graph)
    for vertex, neighbors in graph.items():
        v, i, k = vertex
        triangles = sum(y in graph[x] for x, y in combinations(neighbors, 2))
        assert triangles == int(k == -1)
        if k == 0:
            assert [x for x in neighbors if len(graph[x]) < 3] == [(v, i, 1)]
    return graph, ports


def shift(v, offsets):
    b, kind, c, h, u = v
    indices = order(b, c) if kind == "f" else range(widths[b])
    return b, kind, c, h, tuple(x ^ offsets[b][i] for x, i in zip(u, indices))


def lifts():
    g, h = aux(0), aux(1)
    assert {v[:-1] for v in g} == {v[:-1] for v in h}
    colors = {key: i for i, key in enumerate(sorted({v[:-1] for v in g}), 1)}
    x, a = replace(g, colors, False)
    y, b = replace(h, colors, True)
    walks = walk_tests(g, 0) + walk_tests(h, 1)
    assert walks == 192
    count = 0
    for delta in values(2, 1):
        offsets = (delta[:2], delta[2:3], delta)
        f = {v: shift(v, offsets) for v in g}
        assert len(g) == len(h) and set(f.values()) == h.keys()
        ports = {}
        for v, neighbors in g.items():
            assert {f[w] for w in neighbors} == h[f[v]]
            # 外部边只看对端块号，不能用对端的平移量来指定端口。
            p = []
            for w in a[v]:
                if w[0] == v[0]:
                    target = f[w]
                else:
                    target, = [u for u in b[f[v]] if u[0] == w[0]]
                p.append(b[f[v]].index(target))
            p.extend(range(len(p), 3))
            assert sorted(p) == [0, 1, 2]
            ports[v] = p
        lifted = {(v, i, k): (f[v], ports[v][i], k) for v, i, k in x}
        assert len(x) == len(y) and set(lifted.values()) == y.keys()
        for v, neighbors in x.items():
            assert {lifted[w] for w in neighbors} == y[lifted[v]]
        count += 1
    assert count == 16
    print(f"aux={len(g)}, sorts={len(colors)}, uncolored={len(x)}, walks={walks}, lifts={count}")


if __name__ == "__main__":
    lifts()

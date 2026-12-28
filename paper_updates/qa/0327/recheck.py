"""第 327 篇的有限平面图算例。只依赖标准库，不验证一般定理。"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial, prod


def edge(x, y):
    assert x != y
    return tuple(sorted((x, y)))


def sides(t):
    return [(t[i-1], t[i]) for i in range(3)]


def forest(V, E):
    components = [{v} for v in V]
    for x, y in E:
        a, b = (next(c for c in components if v in c) for v in (x, y))
        if a is b:
            return None
        a.update(b)
        components.remove(b)
    return components


def reach(start, links, forbidden=()):
    found = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y, k in links[x]:
            if y not in found and k not in forbidden:
                found.add(y)
                stack.append(y)
    return found


def cycles(successor):
    left = set(successor)
    result = []
    while left:
        path = []
        x = min(left)
        while x in left:
            left.remove(x)
            path.append(x)
            x = successor[x]
        if x in path:
            result.append(path[path.index(x):])
    return result


def bipyramid(n):
    # 顶点 0 到 n-1 围成赤道。面边界一律按使面在左侧的方向排列。
    assert n >= 4 and n % 2 == 0
    B, W = [], []
    for j in range(n):
        nxt = (j+1) % n
        (B, W)[j % 2].append((n, j, nxt))
        (W, B)[j % 2].append((n+1, nxt, j))
    return B, W


def barycentric():
    # 四面体的重心细分。按原来每个三角形的定向交替赋色。
    B, W = [], []
    mid = {e: i for i, e in enumerate(combinations(range(4), 2), 4)}
    for f, tri in enumerate([(0, 1, 2), (1, 0, 3), (2, 1, 3), (0, 2, 3)], 10):
        for x, y in sides(tri):
            m = mid[edge(x, y)]
            B.append((x, m, f))
            W.append((m, y, f))
    return B, W


def adjacency(B, W):
    black, white, links = {}, {}, defaultdict(list)
    for table, faces in ((black, B), (white, W)):
        for t in faces:
            for x, y in sides(t):
                e = edge(x, y)
                assert e not in table
                table[e] = t
    assert black.keys() == white.keys()
    for e, t in black.items():
        w = white[e]
        x, y = next(k for k in sides(t) if edge(*k) == e)
        assert (y, x) in sides(w)
        links[t].append((w, e))
        links[w].append((t, e))
    assert len(reach(B[0], links)) == len(B)+len(W)
    return black, white, links


def spoke_weights(A, outer, white):
    # 删除外黑面的三条辐条之后，邻接它的三个白面合成无界面。
    infinity = {white[edge(*e)] for e in sides(outer)}

    def region(x, y):
        w = white[edge(x, y)]
        return () if w in infinity else w

    left_right = {}
    dual = defaultdict(list)
    for t in A:
        for j, x in enumerate(t):
            l, r = region(x, t[(j+1) % 3]), region(x, t[j-1])
            left_right[t, x] = l, r
            dual[l].append((r, (t, x), 1))
            dual[r].append((l, (t, x), -1))
    parent = {(): None}
    queue = [()]
    for w in queue:
        for h, e, sign in dual[w]:
            if h not in parent:
                queue.append(h)
                parent[h] = w, e, -sign
    assert parent.keys() == dual.keys()
    a = Counter()
    for w in queue[1:]:
        while w:
            w, e, sign = parent[w]
            a[e] += sign
    for w, arcs in dual.items():
        assert sum(sign*a[e] for _, e, sign in arcs) == (1 if w else 1-len(dual))
    return a


def states(A, X):
    available = [X.intersection(t) for t in A]

    def choices(todo, used):
        if not todo:
            yield tuple(row)
            return
        i = min(todo, key=lambda j: (len(available[j]-used), j))
        for x in sorted(available[i]-used):
            row[i] = x
            yield from choices(todo-{i}, used | {x})
    row = [None]*len(A)
    return list(choices(set(range(len(A))), set()))

def disk(C, r, B, W, black, links):
    wedges = [(C[i-1], C[i]) for i in range(len(C))]
    boundary = {edge(*e) for e in wedges}
    assert len(boundary) == len(C) >= 3
    outside = reach(B[0], links, boundary)
    inside = (set(B) | set(W))-outside
    assert inside and not set(C).intersection(B[0])
    vertices = set().union(*inside)
    assert not vertices.intersection(B[0])
    I = len(vertices)-len(C)
    l = sum(black[e] in inside for e in boundary)
    b, w = len(inside.intersection(B)), len(inside.intersection(W))
    assert b+w == 2*I+len(C)-2 and 3*(b-w) == 2*l-len(C)
    assert b == I+l
    assert all(r[black[edge(x, y)]] == x for x, y in wedges)
    delta = sum(1 if (x, y) in sides(black[edge(x, y)]) else -1 for x, y in wedges)
    x, y = wedges[0]
    t = black[edge(x, y)]
    ccw = ((x, y) in sides(t)) == (t in inside)
    assert delta == (-3 if ccw else 3)
    return ccw


def check_partition(V, faces, E, links, P, required):
    components = forest(V, P)
    assert components and len(components) == 2
    assert required in P and len(P) == len(V)-2
    assert P == {e for e in E if any(set(e) <= c for c in components)}
    for t in faces:
        assert sum(edge(*e) in P for e in sides(t)) == 1
        assert sum(k not in P for _, k in links[t]) == 2
    assert reach(faces[0], links, P) == set(faces)
    return components


def selection(B, W, black, white, links, A, s, V, e0):
    tree = defaultdict(list)
    for t, x in zip(A, s):
        a, b = [white[edge(*e)] for e in sides(t) if x in e]
        tree[a].append((b, (t, x)))
        tree[b].append((a, (t, x)))
    root = white[e0]
    assert reach(root, tree) == set(W)
    seen = {root}
    queue = [root]
    P = {e0}
    for h in queue:
        for w, (t, x) in tree[h]:
            if w not in seen:
                queue.append(w)
                seen.add(w)
                e, = [edge(*e) for e in sides(t) if x in e and white[edge(*e)] == w]
                P.add(e)
    assert len(P) == len(B)
    check_partition(V, B+W, set(black), links, P, e0)
    return P


def cancellation_example():
    # 十二个顶点的例子，列出全部十个黑面和十个白面。
    return ([(10, 2, 3), (1, 5, 2), (11, 3, 4), (10, 9, 8), (9, 6, 7),
             (11, 6, 10), (5, 0, 3), (8, 7, 2), (7, 0, 1), (4, 0, 6)],
            [(5, 3, 2), (1, 0, 5), (4, 3, 0), (7, 1, 2), (11, 10, 3),
             (10, 8, 2), (6, 0, 7), (11, 4, 6), (9, 7, 8), (10, 6, 9)])


def phase(j, weight):
    real, imag = ((1, 0), (0, 1), (-1, 0), (0, -1))[j % 4]
    return real*weight, imag*weight


def trial(B, W):
    black, white, links = adjacency(B, W)
    V = set().union(*B)
    assert len(V)-len(black)+len(B)+len(W) == 2
    all_triangles = {t for t in combinations(sorted(V), 3)
                     if all(edge(*e) in black for e in sides(t))}
    assert all_triangles == {tuple(sorted(t)) for t in B+W}
    # 每个顶点的链环恰为一个圈。
    for v in V:
        neighbor = {}
        for t in B+W:
            if v in t:
                i = t.index(v)
                neighbor[t[(i+1) % 3]] = t[i-1]
        assert set(neighbor) == set(neighbor.values())
        assert len(cycles(neighbor)) == 1
    outer, A = B[0], B[1:]
    X = V-set(outer)
    assert len(X) == len(A) == len(W)-1
    # 逐个子集比较流割下界与密度估计，包含孤立点和根三角形。
    cut_count = 0
    for k in range(len(X)+1):
        for subset in combinations(sorted(X), k):
            S = set(subset)
            U = V-S
            deficit = sum(min(2, len(S.intersection(t))) for t in A)-2*k
            e = sum(set(v) <= U for v in black)
            b = sum(set(t) <= U for t in B)
            assert deficit == 2*len(U)-4-e+b and deficit >= 0
            cut_count += 1
    a = spoke_weights(A, outer, white)
    choices = states(A, X)
    groups = defaultdict(list)
    cyclic = 0
    trees = 0
    disks = 0
    for s in choices:
        Q = [edge(*(set(t)-{x})) for t, x in zip(A, s)]
        parts = forest(V, Q)
        terms = {}
        for r in choices:
            if any(x == y for x, y in zip(r, s)):
                continue
            u = [next(iter(set(t)-{x, y})) for t, x, y in zip(A, r, s)]
            state = dict(zip(A, r))
            dir_cycles = cycles(dict(zip(r, s)))
            q_cycles = cycles(dict(zip(r, u)))
            assert bool(q_cycles) == (parts is None)
            assert sum(map(len, dir_cycles)) == len(X)
            ex = sum(a[t, y] for t, y in zip(A, s))
            J, factors = 0, []
            position = {x: j for j, x in enumerate(r)}
            for C in dir_cycles:
                direct = disk(C, state, B, W, black, links)
                disks += 1
                J += -1 if direct else 1
                j = [position[x] for x in C]
                diff = sum(a[A[i], s[i]]-a[A[i], r[i]] for i in j)
                factors.append(diff if direct else -diff)
                assert factors[-1] > 0
            rel = sum(1 if (x, y) in sides(t) else -1 for t, x, y in zip(A, r, s))
            assert rel == 3*J
            D = tuple(edge(x, y) for x, y in zip(r, s))
            groups[D].append((ex, J, tuple(sorted(factors))))
            terms[r] = J
            for C in q_cycles:
                disk(C, state, B, W, black, links)
                disks += 1
                changed = tuple(z if x in C else x for x, z in zip(r, u))
                assert changed in choices and changed != r
                back = tuple(next(iter(set(t)-{x, y})) if x in C else x
                             for t, x, y in zip(A, changed, s))
                assert back == r
                rel2 = sum(1 if (x, y) in sides(t) else -1 for t, x, y in zip(A, changed, s))
                assert abs(rel-rel2) == 6
        if terms and parts is None:
            cyclic += len(terms)
            assert all(sum(phase(j, 1)[d] for j in terms.values()) == 0 for d in range(2))
        elif terms:
            assert len(parts) == 3 and all(len(c.intersection(outer)) == 1 for c in parts)
            for e in sides(outer):
                selection(B, W, black, white, links, A, s, V, edge(*e))
                trees += 1
    assert groups and trees
    low = min(len(q[0][2]) for q in groups.values())
    expected = 0
    actual = [0, 0]
    for group in groups.values():
        factors = group[0][2]
        c = len(factors)
        assert len(group) == 2**c
        assert all(g[2] == factors for g in group)
        coeff = factorial(c)*prod(factors)
        for j in range(c+1):
            # 直接求各阶导数在零处的值，以一对整数记录实部、虚部。
            value = tuple(sum(phase(t, e**j)[d] for e, t, _ in group) for d in range(2))
            assert value == (phase(-c, coeff) if j == c else (0, 0))
            if j == low:
                for d in range(2):
                    actual[d] += value[d]
                if c == low:
                    expected += coeff
    assert tuple(actual) == phase(-low, expected) and expected > 0
    return (cut_count, len(choices), sum(map(len, groups.values())), len(groups),
            cyclic, trees, disks, low, actual)


def glue():
    # 两个八面体沿一黑一白两个面粘合，直接列出各片上的所有诱导树划分。
    B, W = bipyramid(4)
    left = B[0]
    # 颠倒两个端点，将右片的白色封口面反向贴到左片的黑面上。
    relabel = dict(zip(W[0], reversed(left)))
    relabel.update({v: 6+i for i, v in enumerate(sorted(set(range(6))-set(W[0])))})
    B1, W1 = [[tuple(relabel[x] for x in t) for t in f] for f in (B, W)]
    glued_B = B[1:]+B1
    glued_W = W+W1[1:]
    black, _, links = adjacency(glued_B, glued_W)
    V = set().union(*glued_B)
    assert len(V) == 9

    def parts(bl):
        points = sorted(set().union(*bl))
        E = {edge(x, y) for t in bl for x, y in sides(t)}
        for a in product(range(2), repeat=len(points)-1):
            label = dict(zip(points, (0,)+a))
            P = {e for e in E if label[e[0]] == label[e[1]]}
            components = forest(points, P)
            if components and len(components) == 2 and 1 in a:
                cap, = [edge(*e) for e in sides(left) if edge(*e) in P]
                yield cap, P

    n = 0
    for (e, p), (f, q) in product(parts(B), parts(B1)):
        if e != f:
            continue
        assert p & q == {e}
        check_partition(V, glued_B+glued_W, set(black), links, p | q, e)
        n += 1
    assert n
    return n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    tests = [trial(*bipyramid(n)) for n in [4, 6, 8]]
    tests += [trial(*barycentric()), trial(*cancellation_example())]
    assert tests[-1][4] > 0
    print(tests)
    print("glued", glue())


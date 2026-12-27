"""第 313 篇的有限核算。仅复核下列组合计数和概率恒等式。"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def bits(mask):
    while mask:
        u = mask & -mask
        yield u.bit_length() - 1
        mask -= u


def graphs():
    """第 2 节。按闭邻域外的取值分组，并另外遍历二分之一抽样的全部结果。"""
    counts = Counter()
    for n in range(6):
        edges = list(combinations(range(n), 2))
        for g in range(1 << len(edges)):
            counts["graphs"] += 1
            adj = [0] * n
            pair = [edges[i] for i in bits(g)]
            for x, y in pair:
                adj[x] |= 1 << y
                adj[y] |= 1 << x
            d = max((v.bit_count() for v in adj), default=0)
            common = [(adj[x] & adj[y]).bit_count() for x, y in pair]
            tri = [(1 << x) | (1 << y) | (1 << z)
                   for x, y, z in combinations(range(n), 3)
                   if adj[x] >> y & 1 and (adj[x] & adj[y]) >> z & 1]
            assert sum(common) == 3 * len(tri)
            if not tri:
                counts["triangle_free"] += 1
                ind = [s for s in range(1 << n) if all(not (s & adj[x]) for x in bits(s))]
                total_z = 0
                for x in range(n):
                    by_outside = defaultdict(list)
                    for s in ind:
                        by_outside[s & ~(adj[x] | (1 << x))].append(s)
                    for outside, sets in by_outside.items():
                        z = sum(not (adj[y] & outside) for y in bits(adj[x]))
                        count = len(sets)
                        hit = sum((s & adj[x]).bit_count() for s in sets)
                        assert count == 1 + (1 << z)
                        assert sum(s >> x & 1 for s in sets) == 1
                        assert count <= (2 << z)
                        assert 2 * hit == (z << z) and 4 * hit >= count * z
                        total_z += count * z
                        counts["outside_classes"] += 1
                occupied = sum(adj[v].bit_count() for s in ind for v in bits(s))
                assert total_z <= 4 * occupied <= 4 * max(1, d) * sum(s.bit_count() for s in ind)
            # m=4/d，可取实数。分母用 6d=12pd，避免浮点运算。
            if d >= 2 and d * max(common) <= 4:
                counts["eligible"] += 1
                denominator = 6 * d
                values = []
                for s in range(1 << n):
                    twice_e = sum((adj[v] & s).bit_count() for v in bits(s))
                    t = sum(s & a == a for a in tri)
                    values.append(denominator * (s.bit_count() - t) - twice_e)
                    counts["samples"] += 1
                avg = F(sum(values), denominator << n)
                assert avg == F(n, 2) - F(len(tri), 8) - F(len(pair), 2 * denominator)
                assert avg >= F(3 * n, 8)
                best = max(range(1 << n), key=values.__getitem__)
                remain = best
                for v in bits(best):
                    if (adj[v] & best).bit_count() > denominator:
                        remain ^= 1 << v
                for a in tri:
                    if remain & a == a:
                        remain ^= a & -a
                assert all(remain & a != a for a in tri)
                assert remain.bit_count() >= avg
                assert all((adj[v] & remain).bit_count() <= denominator for v in bits(remain))
    print("graphs", dict(counts))


def incidence(q, d):
    """第 3 节。这里只用素域。点和对偶点都按首个非零坐标为 1 归一化。"""
    points = [(0,) * i + (1,) + y for i in range(d + 1)
              for y in product(range(q), repeat=d - i)]
    n = len(points)
    h = (n - 1) // q
    assert n == sum(q**j for j in range(d + 1))
    rows = [{j for j, y in enumerate(points) if sum(a * b for a, b in zip(x, y)) % q == 0}
            for x in points]
    assert all(len(row) == h for row in rows)
    for i, j in product(range(n), repeat=2):
        assert len(rows[i] & rows[j]) == (h - 1) // q + q**(d - 1) * (i == j)
    w = [(17 * i + 5) % 19 - 9 for i in range(n)]
    sums = [sum(w[a] for a in row) for row in rows]
    assert sum(sums) == h * sum(w)
    assert sum((n * v - h * sum(w))**2 for v in sums) == (
        q**(d - 1) * n * (n * sum(x*x for x in w) - sum(w)**2))
    print("incidence", q, d, n, n*n)
    return points, rows


def flags(points, rows):
    """PG(4,2) 的有序旗标团。状态是仍可接在当前序列之后的全部旗标。"""
    pairs = [(i, j) for i, row in enumerate(rows) for j in sorted(row)]
    assert len(pairs) == 31 * 15
    successors = [sum(1 << i for i, (c, e) in enumerate(pairs)
                      if e in rows[a] and b not in rows[c]) for a, b in pairs]
    swapped = [pairs.index((b, a)) for a, b in pairs]
    for i, j in product(range(len(pairs)), repeat=2):
        assert (successors[i] >> j & 1) == (successors[swapped[j]] >> swapped[i] & 1)
    state = Counter({(1 << len(pairs)) - 1: 1})
    counts = []
    for k in range(1, 6):
        nxt = Counter()
        for mask, mult in state.items():
            for i in bits(mask):
                nxt[mask & successors[i]] += mult
        state = nxt
        counts.append(sum(state.values()))
    assert counts[3] > 0 and counts[4] == 0
    print("ordered cliques", counts)
    # 在 F_2^5 中加一个向量，按张成空间去重。
    vectors = [sum(u << i for i, u in enumerate(x)) for x in points]
    spaces = {frozenset([0])}
    sizes = []
    for r in range(6):
        sizes.append(len(spaces))
        for v in spaces:
            assert len(v) == 1 << r
            b = {j for j, y in enumerate(vectors) if y in v}
            a = set(range(31)).intersection(*(rows[j] for j in b))
            count = sum(i in a and j in b for i, j in pairs)
            assert count == (2**r - 1) * (2**(5-r) - 1) <= 4 * 2**3
        spaces = {v.union(x ^ y for x in v) for v in spaces for y in vectors if y not in v}
    assert sizes == [1, 31, 155, 155, 31, 1]
    print("rectangles", sizes)


def score(points, rows):
    """第 9 节。只检验给定中心未抽到且自身集未命中时的单批恒等式及两批展开。"""
    # q=2，取 L=n' log(2)/q。各点在单批中未被命中的概率恰为 1/2。
    # x 属于训练集，其余外部点成对选在过 x 的不同径向直线上。
    x = 0
    pencil = sorted(rows[x])
    lines = {frozenset((i, points.index(tuple(a ^ b for a, b in zip(points[x], y)))))
             for i, y in enumerate(points) if i != x}
    assert all(len(z) == 2 for z in lines)
    order = [i for z in sorted(lines, key=min) for i in sorted(z)]
    outside = order[:5]
    own = {order[5]}
    training = set(outside) | own | {x}
    assert len(training) == 7
    b0 = F(1, 2**((len(training) - len(own)) // 2))
    inside = [set(outside) & rows[h] for h in pencil]
    # 把每个取值放大 8 倍。
    values = []
    for s in range(1 << len(outside)):
        hits = {outside[i] for i in bits(s)}
        values.append([8 * int(not hits & a) - 1 for a in inside])
    n = len(values)
    second = 0
    for i, a in enumerate(inside):
        p = F(1, 2**len(a))
        assert F(sum(v[i] for v in values), 8*n) == p - b0
        for j, b in enumerate(inside):
            overlap = sum(len(z & set(outside)) for z in lines
                          if z <= rows[pencil[i]] and z <= rows[pencil[j]])
            assert overlap == len(a & b)
            t = F(1, 2**len(b))
            moment = F(sum(v[i] * v[j] for v in values), 64*n)
            assert moment == (p-b0) * (t-b0) + p*t * (2**overlap - 1)
            second += moment**2
    observed = sum(sum(a * b for a, b in zip(u, v))**2
                   for u, v in product(values, repeat=2))
    assert F(observed, (64*n)**2) == second
    print("score", len(pencil), len(pencil)**2, n*n, second)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用 assert")
    graphs()
    for prime, dim in product((2, 3), (2, 3, 4)):
        pg, neighborhoods = incidence(prime, dim)
        if prime == 2:
            score(pg, neighborhoods)
            if dim == 4:
                flags(pg, neighborhoods)

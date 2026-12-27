"""第 318 篇的独立有限算例。只检验所列实例，不验证一般证明。"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import ceil, prod


def partitions(vertices):
    """用加入最后一个元素的方式无重复地枚举集合划分。"""
    if not vertices:
        yield ()
        return
    head, *tail = vertices
    for blocks in partitions(tail):
        yield ((head,),) + blocks
        for i, block in enumerate(blocks):
            yield blocks[:i] + ((head,) + block,) + blocks[i + 1:]


def connected(edges):
    reached = {0}
    for _ in range(3):
        for u, v in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    return len(reached) == 4


def trees_and_cuts():
    vertices = tuple(range(4))
    edges = tuple(combinations(vertices, 2))
    trees = [idx for idx in combinations(range(6), 3)
             if connected([edges[j] for j in idx])]
    assert len(trees) == 16
    cuts = []
    for blocks in partitions(vertices):
        if len(blocks) == 1:
            continue
        which = {v: i for i, block in enumerate(blocks) for v in block}
        crossing = [j for j, (u, v) in enumerate(edges) if which[u] != which[v]]
        cuts.append((len(blocks) - 1, crossing))
    assert len(cuts) == 14

    @lru_cache(None)
    def packing(multiplicities):
        best = 0
        for tree in trees:
            if all(multiplicities[j] > 0 for j in tree):
                left = tuple(m - int(j in tree) for j, m in enumerate(multiplicities))
                best = max(best, 1 + packing(left))
        return best

    histogram = [0] * 5
    tested = 0
    for ms in product(range(3), repeat=6):
        bound = min(sum(ms[j] for j in ids) // d for d, ids in cuts)
        assert packing(ms) == bound
        histogram[bound] += 1
        lap = [[0] * 4 for _ in vertices]
        for (u, v), m in zip(edges, ms):
            lap[u][u] += m
            lap[v][v] += m
            lap[u][v] -= m
            lap[v][u] -= m
        for x in product((0, 1), repeat=4):
            if 0 < sum(x) < 4:
                lhs = sum(x[i] * lap[i][j] * x[j] for i in vertices for j in vertices)
                assert lhs == sum(m for m, (u, v) in zip(ms, edges) if x[u] != x[v])
                tested += 1
    return sum(histogram), tested, histogram


def hierarchies(vertices):
    """每项列出所有非根节点的顶点集及父节点的顶点集。"""
    if len(vertices) == 1:
        yield ()
        return
    for parts in partitions(vertices):
        if len(parts) == 1:
            continue
        for children in product(*(hierarchies(p) for p in parts)):
            yield tuple((p, vertices) for p in parts) + sum(children, ())


def parent_boundaries():
    vertices = tuple(range(4))
    tested = 0
    for hierarchy in hierarchies(vertices):
        for u, v in combinations(vertices, 2):
            seen = [(a, b) for a, b in hierarchy
                    if u in b and v in b and ((u in a) != (v in a))]
            assert len(seen) == 2 and seen[0][1] == seen[1][1]
            tested += 1
    return tested


def mixed_characteristic():
    """二维，三个独立向量。把各自的概率放大六倍，仅用整数。"""
    vectors = [(0, 0), (0, 1), (1, 0), (1, 1), (1, -1)]
    distributions = []
    for x, y in combinations(vectors, 2):
        for a in (2, 3):
            outcomes = ((x, a), (y, 6 - a))
            entries = tuple(sum(w * v[i] * v[j] for v, w in outcomes)
                            for i, j in ((0, 0), (0, 1), (1, 1)))
            distributions.append((outcomes, entries))
    count = events = 0
    for sample in product(distributions, repeat=3):
        outcomes, matrices = zip(*sample)
        # 附录 A 的微分式。三次及更高项为零，二次项只保留不同指标。
        linear = sum(a + c for a, _, c in matrices)
        constant = sum(a * f + c * d - 2 * b * e
                       for (a, b, c), (d, e, f) in combinations(matrices, 2))
        assert linear * linear >= 4 * constant
        trace = determinant = 0
        for triple in product(*outcomes):
            vs, weights = zip(*triple)
            p = prod(weights)
            a = sum(x * x for x, y in vs)
            b = sum(x * y for x, y in vs)
            c = sum(y * y for x, y in vs)
            trace += p * (a + c)
            determinant += p * (a * c - b * b)
            events += 1
        assert (trace, determinant) == (36 * linear, 6 * constant)
        count += 1
    return count, events


def compact_bags():
    """附录 B.3。以球半径为一，枚举切分与转入下一阶段时的容量变化。"""
    splits = changes = 0
    for diameter in (2, 3, 4, Q(9, 2)):
        for next_diameter in (0, Q(1, 18), Q(1, 12)):
            fresh = 1 - 6 * next_diameter
            assert fresh >= Q(1, 2)
            for size in (ceil(36 * diameter), ceil(36 * diameter) + 7):
                for span in (0, diameter / Q(2), diameter):
                    for left, right in product((0, 1, 6 * diameter, 7 * diameter), repeat=2):
                        width = left + right + span + 2
                        old = max(0, width - 6 * diameter)
                        remaining = sum(max(0, side - 6 * diameter) for side in (left, right))
                        assert remaining + size * fresh >= old + Q(size, 4)
                        splits += 1
            shrink = 2 + diameter
            for width in range(40):
                old = max(0, width - 6 * diameter)
                new = max(0, width - 2 * shrink - 6 * next_diameter)
                assert old <= new
                changes += 1
    return splits, changes


def assigned_bags():
    """附录 B.4。按当前球半径归一化，检查稠密、稀疏及收缩步骤。"""
    dense = sparse = shrink = 0
    for c4 in range(3, 10):
        minimum = 2 * (c4 + 1 + 4 * (c4 + 2)**2)
        for c3 in (minimum, minimum + 1, 10000):
            theta = Q(c4, 6 * c3)
            assert theta <= Q(1, 12 * (c4 + 2)) <= Q(1, 60)
            for ratio in (0, Q(1, 12 * c4), Q(1, 6 * c4)):
                fresh = 1 - c4 * ratio
                assert fresh >= Q(5, 6) and fresh / 4 >= theta
                for m in (3 * (c3 - 1), 3 * c3, 6 * c3):
                    for span in (Q(m, 4), Q(m, 3) - Q(1, 100)):
                        assert -span - 4 - c4 + Q(3, 4) * m * fresh >= 0
                        dense += 1
                for span in (c3 - 1, c3, 2 * c3):
                    for m in (1, 3 * span - 1, 3 * span):
                        p = Q(span - c4, 2 * (c4 + 2))
                        assert p - (2 * c4 + 2) >= theta * m
                        sparse += 1
                for width in (0, c4, c4 + 1, 2 * c3 + 1, 2 * c3 + 2, 4 * c3):
                    for scale in (1, 2 * (c4 + 2)):
                        prev = Q(max(0, width - c4), scale)
                        after = Q(max(0, width - c4 * ratio), scale)
                        restricted = Q(max(0, width - 2 * (c3 + 1) - c4 * ratio), scale)
                        assert after - prev >= Q(c4, 3 * c3) * (prev - restricted) >= 0
                        shrink += 1
    return dense, sparse, shrink


def sperner():
    """标准单形的一次重心细分。顶点用非空支撑集的位掩码表示。"""
    tested = []
    for d in range(4):
        vertices = range(d + 1)
        supports = range(1, 1 << (d + 1))
        choices = [[j for j in vertices if support & (1 << j)] for support in supports]
        cells = []
        for perm in permutations(vertices):
            cells.append([sum(1 << i for i in perm[:t + 1]) - 1 for t in vertices])
        labellings = 0
        for labels in product(*choices):
            full = sum(len({labels[idx] for idx in cell}) == d + 1 for cell in cells)
            assert full % 2 == 1
            labellings += 1
        tested.append(labellings)
    return tested


if __name__ == '__main__':
    assert __debug__
    for test in (trees_and_cuts, parent_boundaries, mixed_characteristic,
                 compact_bags, assigned_bags, sperner):
        print(test.__name__, test())

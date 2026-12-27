"""第 315 篇的有限组合抽查。只用 Python 标准库，不验证渐近命题或证明。"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, pairwise, product
from math import prod


def distance(a, b):
    return (a ^ b).bit_count()


def cubes():
    # 第 1 节。用相邻关系生成二分部，另用反射递推构造路和圈。
    order = [0]
    assert len(order) == 2**0
    for n in range(1, 13):
        half = 1 << (n - 1)
        order = order + [x + half for x in reversed(order)]
        assert sorted(order) == list(range(2 * half))
        assert all(distance(x, y) == 1 for x, y in pairwise(order))
        if n >= 2:
            assert distance(order[0], order[-1]) == 1
        colors = {0: 0}
        todo = [0]
        arcs = 0
        while todo:
            v = todo.pop()
            for i in range(n):
                w = v ^ (1 << i)
                if w not in colors:
                    colors[w] = 1 - colors[v]
                    todo.append(w)
                assert colors[v] != colors[w]
                arcs += 1
        assert Counter(colors.values()) == {0: half, 1: half}
        assert arcs // 2 == n * half
        if n >= 2:
            a, b = (1 << n) - 1, half - 1
            assert max(a, b) < len(order) and min(a, b) < half
            assert a + b + 1 == 3 * half - 1
    return len(order)


def syndrome(w, ids):
    s = 0
    for i, a in enumerate(ids):
        if (w >> i) & 1:
            s ^= a
    return s


def projections():
    # 第 10、14 节。包括编号为零的坐标、零伴随式及大小为一的块。
    cases = stars = 0
    for h in (1, 2, 4, 8):
        ids = range(h)
        image = [z ^ (1 << syndrome(z, ids)) for z in range(1 << h)]
        fibers = defaultdict(set)
        for z, x in enumerate(image):
            assert distance(z, x) == 1 and syndrome(x, ids) == 0
            fibers[x].add(z)
        assert set(fibers) == {x for x in range(1 << h) if syndrome(x, ids) == 0}
        for x, pre in fibers.items():
            assert pre == {x ^ (1 << i) for i in ids}
            sites = {image[z ^ (1 << i)] for z in pre for i in ids}
            assert all(distance(a, b) <= 6 for a, b in combinations(sites, 2))
        for z in range(1 << h):
            u = syndrome(z, ids)
            nbrs = [image[z ^ (1 << i)] for i in ids]
            assert all(x == z ^ (1 << i) ^ (1 << (i ^ u)) for i, x in enumerate(nbrs))
            assert set(Counter(nbrs).values()) == {2 if u else h}
            assert all(distance(image[z], x) <= 3 for x in nbrs)
            cases += 1
    for n in range(1, 13):
        sizes = [1 << i for i in range(n.bit_length()) if n & (1 << i)]
        def project(z):
            out = []
            for h in sizes:
                block = z % (1 << h)
                z >>= h
                out.append(block ^ (1 << syndrome(block, range(h))))
            return tuple(out)
        images = [project(z) for z in range(1 << n)]
        assert set(Counter(images).values()) == {prod(sizes)}
        for z, x in enumerate(images):
            counts = Counter(images[z ^ (1 << i)] for i in range(n))
            assert sum(j == 1 for j in counts.values()) == n % 2
            assert all(sum(a != b for a, b in zip(x, y)) == 1 for y in counts)
            stars += 1
    return cases, stars


def prefix_tilings():
    # 第 13 节。用分母为 32 的二进网格核对向上舍入。向量长度为一至六，原权重为一至四。
    vectors = set()
    for n in range(1, 7):
        for a in product(range(1, 5), repeat=n):
            total = sum(a)
            # 向上舍入为 2 的幂。若 p 不是二进有理数，仍全程使用整数。
            parts = []
            for weight in a:
                size = 1
                while size * total < 32 * weight:
                    size *= 2
                assert 32 * weight <= size * total < 64 * weight
                parts.append((size, weight))
            end = kept = 0
            owner = []
            lengths = []
            for size, weight in sorted(parts, reverse=True):
                assert end % size == 0 and end + size <= 32
                owner.extend([len(lengths)] * size)
                lengths.append(5 - (size.bit_length() - 1))
                kept += weight
                end += size
                if end == 32:
                    break
            assert end == 32 and 2 * kept > total
            vectors.add(tuple(a))
            for x, i in enumerate(owner):
                destinations = {owner[x ^ (16 >> j)] for j in range(lengths[i])}
                assert i not in destinations and len(destinations) == lengths[i]
    return len(vectors)


def late_classes():
    # 第 16、18 节。只检验给定分配的有限恒等式，不代入渐近参数限额。
    stars = checks = 0
    for n in range(5, 13):
        H = 1 << (n - 1).bit_length()
        half = H // 2
        ids = list(range(n))
        # H_0 为低半区。L 由最高位和最低位张成。
        classes = [0, half, 1, half + 1]
        def coset(a):
            return min(a ^ b for b in classes)
        axes = {0, 2}
        assert len({coset(ids[a]) for a in axes}) == len(axes)
        syn = [syndrome(w, ids) for w in range(1 << n)]
        odd = Counter(s for w, s in enumerate(syn) if w.bit_count() % 2)
        assert odd == {s: (1 << (n - 1)) // H for s in range(H)}
        for v, s in enumerate(syn):
            if v.bit_count() % 2:
                continue
            late = {i: syn[v ^ (1 << i)] for i in ids if syn[v ^ (1 << i)] in classes}
            assert len(set(late.values())) == len(late) and len(axes & late.keys()) <= 1
            for j in range(1, len(classes) + 1):
                assert j // 2 <= sum(t in classes[-j:] for t in late.values()) <= j
            stars += 1
        # 按陪集记录奇偶性。两步可达的两个后期角色有相同的记录。
        P = [syndrome(w, [1 << coset(a) for a in ids]) for w in range(1 << n)]
        for b, s in enumerate(syn):
            if not (b.bit_count() % 2 and s in classes):
                continue
            for k in ids:
                w = b ^ (1 << k)
                assert P[w] == P[b] ^ (1 << coset(syn[w]))
                for j in ids:
                    other = w ^ (1 << j)
                    if syn[other] in classes:
                        assert P[other] == P[b]
                        checks += 1
    return stars, checks


def repeated_slots():
    # 第 17 节。包含一个固定槽位，以出现次数和集合基数两种方式计算重叠秩。
    cases = 0
    for length in range(1, 7):
        for slots in product(range(5), repeat=length):
            j = length - len(set(slots) - {0})
            counts = Counter(slots)
            assert j == counts[0] + sum(v - 1 for k, v in counts.items() if k)
            assert sum(v for k, v in counts.items() if not k or v > 1) <= 2 * j
            cases += 1
    return cases


def endpoint_graphs():
    # 第 18 节。枚举无自环、允许平行边的多重图，直接枚举端点选择，
    # 再独立按连通分支的边数、顶点数检查是否存在霍尔障碍。
    cases = failures = 0
    pairs = list(combinations(range(5), 2))
    for r in range(1, 7):
        for rows in combinations_with_replacement(pairs, r):
            possible = any(len(set(chosen)) == r for chosen in product(*rows))
            components = [{v} for v in range(5)]
            for x, y in rows:
                parts = [c for c in components if x in c or y in c]
                components = [c for c in components if c not in parts] + [set.union(*parts)]
            violating = [c for c in components if sum(x in c for x, _ in rows) > len(c)]
            assert possible == (not violating)
            assert all(len(c) >= 2 and sum(x in c for x, _ in rows) >= 3 for c in violating)
            failures += bool(violating)
            cases += 1
    return cases, failures


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("复算时请勿关闭断言。")
    print("Gray order, last size", cubes())
    print("projection words and product stars", projections())
    print("prefix tilings", prefix_tilings())
    print("even stars and late two-step walks", late_classes())
    print("slot sequences", repeated_slots())
    print("endpoint multigraphs and obstructions", endpoint_graphs())

"""第 254 篇的有限例检。仅使用标准库，不验证一般定理或 ETH。"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod


D = range(4)
PAIRS = tuple(combinations(D, 2))
TRIPLES = tuple(combinations(D, 3))
INDEX = {p: i for i, p in enumerate(PAIRS)}


def graph(n, mask):
    a = [set() for _ in range(n)]
    for bit, (u, v) in enumerate(combinations(range(n), 2)):
        if (mask >> bit) & 1:
            a[u].add(v)
            a[v].add(u)
    return a


def brute(a, part, t):
    """枚举主顶点单射，再对每个有下标的辅助顶点逐一数像。"""
    total = 0
    for z in permutations(part, t):
        if any(y not in a[x] for x, y in combinations(z, 2)):
            continue
        options = 1
        for u, v in combinations(z, 2):
            for w in z:
                if w != u and w != v:
                    options *= sum(u in a[x] and v in a[x] and w in a[x] for x in part)
        total += options
    return total


def edge(atom, i, j):
    return atom[INDEX[min(i, j), max(i, j)]] == 1


def separate_count(color):
    atom, lists = color
    if not all(v == 1 for v in atom):
        return 0
    value = 1
    for triple in TRIPLES:
        i, = set(D) - set(triple)
        common = sum(all(edge(typ, i, p) for p in triple) for typ in lists[i])
        value *= common ** 3
    return value


@cache
def unpack_joint(color):
    """仅从第一轮颜色中读取边和三元组的公共邻点数。"""
    atom, vectors = color
    counts = {triple: 0 for triple in TRIPLES}
    for vector in vectors:
        adj = [edge(vector[(p + 1) % 4], (p + 1) % 4, p) for p in D]
        for triple in TRIPLES:
            counts[triple] += all(adj[p] for p in triple)
    return atom, counts


def joint_count(color):
    old, vectors = color
    total = 0
    for vector in vectors:
        # 位置 4 是新增位置。用略去最小外部位置的那个面读取各因子。
        faces = vector + (old,)

        def factor(subset):
            omit = next(i for i in range(5) if i not in subset)
            coords = tuple(sorted(omit if p == 4 else p for p in subset))
            atom, counts = unpack_joint(faces[omit])
            if len(coords) == 2:
                return edge(atom, *coords)
            return counts[coords] ** 3

        if all(factor(p) for p in combinations(range(5), 2)):
            total += prod(factor(t) for t in combinations(range(5), 3))
    return total


def check(a, parts):
    """不交并时先细化所有元组，再仅按各部分的纯元组统计。"""
    y = range(len(a))
    atom = {x: tuple(2 if x[i] == x[j] else int(x[j] in a[x[i]]) for i, j in PAIRS)
            for x in product(y, repeat=4)}

    def vectors(x, table):
        return tuple(sorted(tuple(table[x[:i] + (w,) + x[i + 1:]]
                                  for i in D) for w in y))

    first = {x: (typ, vectors(x, atom)) for x, typ in atom.items()}
    for part in parts:
        sep, joint = Counter(), Counter()
        for x in product(part, repeat=4):
            typ, joint_list = first[x]
            sep[typ, tuple(tuple(sorted(v)) for v in zip(*joint_list))] += 1
            joint[first[x], vectors(x, first)] += 1
        assert sum(sep.values()) == sum(joint.values()) == len(part) ** 4
        for hist, read, t in ((sep, separate_count, 4), (joint, joint_count, 5)):
            got = sum(mult * read(c) for c, mult in hist.items())
            assert got == brute(a, part, t)
            n = len(part)
            if n >= t and all(len(a[u]) == n - 1 for u in part):
                assert got == factorial(n) // factorial(n - t) * (n - 3) ** (3 * comb(t, 3))
    unpack_joint.cache_clear()
    return len(atom), sum(len(p) ** 4 for p in parts)


def choices():
    # 每个取值域由一位组成。对六对下标分别施加相同或相反的标号要求。
    successful = witnesses = 0
    for flip in product(range(2), repeat=6):
        valid = sum(all(d[i] == (d[j] ^ flip[k]) for k, (i, j) in enumerate(PAIRS))
                    for d in product(range(2), repeat=4))
        extensions = 0
        for d in product(range(2), repeat=4):
            count = 1
            for k, (i, j) in enumerate(PAIRS):
                for ell in D:
                    if ell not in (i, j):
                        # 第三个主类型的取值不参与检验。
                        count *= sum(q == d[i] and q == d[j] ^ flip[k] for q in (0, 1))
            extensions += count
        assert valid == extensions
        successful += bool(valid)
        witnesses += valid
    assert (successful, witnesses) == (8, 16)
    return successful, witnesses


if __name__ == "__main__":
    samples = [(4, m) for m in range(64)]
    samples += [(n, (1 << comb(n, 2)) - 1 - m) for n in (5, 6) for m in (0, 1, 3, 7, 12)]
    rows = [check(graph(n, m), [range(n)]) for n, m in samples]
    for left, right in ((4, 1), (5, 2), (4, 5)):
        a = graph(left, (1 << comb(left, 2)) - 1)
        b = graph(right, (1 << comb(right, 2)) - 1)
        a.extend({v + left for v in adj} for adj in b)
        rows.append(check(a, (range(left), range(left, left + right))))
    print("graphs, unions, refined and pure tuples", len(samples), 3,
          sum(r[0] for r in rows), sum(r[1] for r in rows))
    print("successful systems and choices among 64 systems", *choices())


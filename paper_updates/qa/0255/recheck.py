"""第 255 篇。穷举小圈的提升、缓冲器的像，并检查接缝处势的调整。"""
from itertools import product


BITS = (0, 1)
NONEMPTY = ((0,), (1,), BITS)


def all_tables(domain):
    return (dict(zip(domain, bits)) for bits in product(BITS, repeat=len(domain)))


def cycle_check(domains):
    """引理 4.3。直接检验零圈和条件。另从全部一元函数生成可提升的边表。"""
    r = len(domains)
    addresses = list(product(*domains))
    edges = [(i, a, b) for i in range(r) for a in domains[i] for b in domains[(i + 1) % r]]
    coordinates = [(i, a) for i, dom in enumerate(domains) for a in dom]
    liftable = set()
    for y in all_tables(coordinates):
        liftable.add(tuple(y[i, a] ^ y[(i + 1) % r, b] for i, a, b in edges))
    assert len(liftable) == 2 ** (len(coordinates) - 1)
    zero = set()
    for g in all_tables(edges):
        if all(not sum(g[i, a[i], a[(i + 1) % r]] for i in range(r)) % 2 for a in addresses):
            zero.add(tuple(g.values()))
    assert liftable == zero
    return 2 ** len(edges), len(zero)


def translate(values, shift):
    return {x ^ shift for x in values}


def buffer_check():
    """按式 (7.1) 直接枚举所有非空缓冲器子集，并比较三项平移后的像。"""
    pairs = tuple(product(BITS, repeat=2))
    buffers = [set(x for i, x in enumerate(pairs) if (mask >> i) & 1) for mask in range(1, 16)]
    total = possible = 0
    for src, dst, a, b, c in product(NONEMPTY, NONEMPTY, BITS, BITS, BITS):
        passing = []
        for q in buffers:
            total += 1
            if ({u for u, v in q} == translate(src, a)
                    and {v for u, v in q} == translate(src, b)
                    and {u ^ v for u, v in q} == translate(dst, c)):
                passing.append(q)
        if len(src) == 1:
            fixed = {(src[0] ^ a, src[0] ^ b)}
            assert passing == ([fixed] if set(dst) == {a ^ b ^ c} else [])
        else:
            chosen = {(u, v) for u, v in pairs if u ^ v in translate(dst, c)}
            assert chosen in passing
        possible += bool(passing)
    # 式 (7.3) 的两个自连接副本要求同一地址的标量分别等于 0 和 1。
    allowed = []
    for c in BITS:
        allowed.append({x for x, u, v in product(BITS, repeat=3)
                        if x == u == v and (u ^ v ^ x) == c})
    assert allowed == [{0}, {1}] and allowed[0].isdisjoint(allowed[1])
    return total, possible


def ring_check():
    """式 (5.5) 的水平边。含图 2 的四行示意及构造允许的 32 行。"""
    cases = 0
    for r in (4, 32):
        for d in (1, 2):
            values = range(1 << d)
            # 四行遍历全部势。32 行取零、每个坐标基向量和全一。
            if r == 4:
                potentials = product(values, repeat=r)
            else:
                potentials = [(0,) * r, ((1 << d) - 1,) * r]
                potentials += [tuple((i == j) << k for i in range(r)) for j in range(r) for k in range(d)]
            for m in potentials:
                for h, g in product(values, repeat=2):
                    old = [m[i] ^ m[(i + 1) % r] ^ (h if i == r - 1 else 0) for i in range(r)]
                    for cut in range(r):
                        new = [x ^ (g if i > cut else 0) for i, x in enumerate(m)]
                        updated = [new[i] ^ new[(i + 1) % r] ^ (h ^ g if i == r - 1 else 0)
                                   for i in range(r)]
                        assert all((old[i] ^ updated[i]) == (g if i == cut else 0) for i in range(r))
                        cases += 1
    return cases


if __name__ == "__main__":
    tests = [cycle_check(sets) for sets in product(NONEMPTY, repeat=3)]
    tests.append(cycle_check((BITS,) * 4))
    print("cycle domains, tables, liftable", len(tests), *(sum(c) for c in zip(*tests)))
    print("buffer tests, feasible image requirements", *buffer_check())
    print("ring adjustments", ring_check())


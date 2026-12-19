"""第 249 篇。独立穷举小匹配幺半群，并按局部匹配表示逐词对照直接运行。"""
from itertools import product
from random import Random
from collections import Counter


def matchings(m):
    partner = [-1] * (2*m)

    def extend(start):
        while start < 2*m and partner[start] >= 0:
            start += 1
        if start == 2*m:
            yield tuple(partner)
            return
        for j in range(start+1, 2*m):
            if partner[j] == -1:
                partner[start], partner[j] = j, start
                yield from extend(start+1)
                partner[start] = partner[j] = -1

    yield from extend(0)


def check_matching(a):
    assert all(i != j and 0 <= j < len(a) and a[j] == i for i, j in enumerate(a))


def mul(a, b):
    """端口按先左再右编号，沿边走到下一个外部端点。"""
    assert len(a) == len(b)
    m = len(a)//2
    result = [-1] * (2*m)
    for i in range(2*m):
        if result[i] != -1:
            continue
        side, j = int(i >= m), i
        for _ in range(2*m+2):
            j = (a, b)[side][j]
            if side == (j >= m):
                break
            j += m if side else -m
            side ^= 1
        else:
            raise AssertionError("外部路径没有终点")
        result[i], result[j] = j, i
    return tuple(result)


def rank(a):
    m = len(a)//2
    return sum(j >= m for j in a[:m])


def support(a):
    m = len(a)//2
    return frozenset(i for i in range(m) if a[i] != m+i)


def reduce_at(e, a):
    m = len(e)//2
    keep = [i for i in range(m) if e[i] >= m]
    ports = keep + [e[i] for i in keep]
    return tuple(ports.index(a[i]) for i in ports)


def algebra(m):
    ds = list(matchings(m))
    size = len(ds)
    index = {d: i for i, d in enumerate(ds)}
    ranks = list(map(rank, ds))
    supports = list(map(support, ds))
    tab = [[index[mul(a, b)] for b in ds] for a in ds]
    counter = Counter()
    for i, j in product(range(size), repeat=2):
        ij = tab[i][j]
        assert ranks[ij] <= min(ranks[i], ranks[j])
        assert supports[ij] <= supports[i] | supports[j]
        for k in range(size):
            assert tab[ij][k] == tab[i][tab[j][k]]
    for i, e in enumerate(ds):
        assert m-ranks[i] <= len(supports[i])
        if tab[i][i] != i:
            continue
        counter["idempotents"] += 1
        assert len(supports[i]) <= 2*(m-ranks[i])
        sand = [tab[tab[i][j]][i] for j in range(size)]
        corner = {j: reduce_at(e, ds[j]) for j in set(sand)}
        assert len(set(corner.values())) == len(corner)
        assert not support(corner[i])
        for j, a in corner.items():
            check_matching(a)
            assert rank(a) == ranks[j]
            for k, b in corner.items():
                assert mul(a, b) == corner[tab[j][k]]
                counter["corner_products"] += 1
        for mask in range(1 << m):
            selected = {h for h in range(m) if mask >> h & 1}
            common = set()
            for j, z in enumerate(sand):
                if supports[j] <= selected:
                    common.update(support(corner[z]))
            assert len(common) <= len(selected)
            counter["sets"] += 1
    counter["diagrams"] = size
    counter["triples"] = size**3
    return counter


def cell(symbol, table, accepting, positive):
    """独立于相邻符号和输入长度，生成某个符号在两侧端口上的配对。"""
    s = len(table[symbol])
    start = s if positive else 0
    sink = s + int(positive)
    n = sink + 1
    k = 4*n*n
    # 若约定至少须转移一次，新的初始副本只沿用原来第 0 行的出转移。
    def successor(p):
        if p == sink:
            return None if symbol == ">" else (sink, 1)
        if p in accepting:
            return sink, 0
        return table[symbol][0 if p == s else p]

    # 每次关联记录一对入、出端。接线后的通道分支由并查集求出。
    parent = list(range(2*k))
    incidences = [[] for _ in range(n)]

    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def join(i, j):
        parent[find(i)] = find(j)

    for side in (0, 1):
        offset = k*side
        if symbol == ("<", ">")[side]:
            incidences[(start, sink)[side]].append((offset, offset+1))
            for i in range(offset+2, offset+k, 2):
                join(i, i+1)
            continue
        for slot, (d, p, q) in enumerate(product((-1, 1), range(n), range(n))):
            # 同一指标先向右、再向左。左侧第一条为入，右侧则为出。
            base = offset + 2*slot
            tips = (base+side, base+1-side)
            if d == (1 if side == 1 else -1):
                if successor(p) == (q, d):
                    incidences[p].append(tips)
                else:
                    join(*tips)  # 未用的槽位在自己的度一叶子处反射。
            else:
                incidences[q].append(tips)

    for p in range(n):
        step = successor(p)
        if step is not None and step[1] == 0:
            a = len(parent)
            parent.extend([a, a+1])
            incidences[p].append((a, a+1))
            incidences[step[0]].append((a+1, a))
    for cycle in incidences:
        for i, (incoming, _) in enumerate(cycle):
            join(incoming, cycle[(i+1) % len(cycle)][1])
    groups = {}
    for i in range(2*k):
        groups.setdefault(find(i), []).append(i)
    mates = [-1]*(2*k)
    for pair in groups.values():
        a, b = pair
        mates[a], mates[b] = b, a
    check_matching(mates)
    return tuple(mates)


def direct(word, table, accepting, positive):
    """直接运行原自动机，按配置是否重现判别不接受的无限计算。"""
    tape = "<" + word + ">"
    seen = set()
    cell_index = state = 0
    while True:
        if state in accepting and (not positive or seen):
            return "accept"
        if (cell_index, state) in seen:
            return "loop"
        seen.add((cell_index, state))
        step = table[tape[cell_index]][state]
        if step is None:
            return "halt"
        state, d = step
        cell_index += d
        assert 0 <= cell_index < len(tape)


def machines():
    def options(a, n):
        moves = (0, 1) if a == "<" else (-1, 0) if a == ">" else (-1, 0, 1)
        return [None] + list(product(range(n), moves))

    alphabet = "<ab>"
    for rules in product(*(options(a, 1) for a in alphabet)):
        for accepting in (set(), {0}):
            yield {a: [x] for a, x in zip(alphabet, rules)}, accepting
    rng = Random(249)
    for s in (2, 3):
        for _ in range(48):
            yield {a: [rng.choice(options(a, s)) for _ in range(s)] for a in alphabet}, {
                i for i in range(s) if rng.randrange(2)}
    # 一次右扫，随后回到左端标记，最后通过一次原地移动接受。
    yield {"<": [(0, 1), (2, 0), None], ">": [(1, -1), None, None],
           "a": [(0, 1), (1, -1), None], "b": [(0, 1), (1, -1), None]}, {2}


def simulation():
    results = Counter()
    words = ["".join(w) for k in range(4) for w in product("ab", repeat=k)]
    for table, accepting in machines():
        results["machines"] += 1
        for positive in (False, True):
            ds = {symbol: cell(symbol, table, accepting, positive) for symbol in table}
            k = 4 * (len(table["a"])+1+int(positive))**2
            assert all(len(d) == 2*k for d in ds.values())
            for word in words:
                diagram = ds["<"]
                for a in word + ">":
                    diagram = mul(diagram, ds[a])
                check_matching(diagram)
                direct_result = direct(word, table, accepting, positive)
                cross = sum(k <= diagram[i] < k+2 for i in (0, 1))
                assert cross == (2 if direct_result == "accept" else 0)
                results[positive, direct_result] += 1
    return results


def relation_image():
    # 只在关系像中检查添加、夹乘与限制，未假定存在满足条件的匹配提升。
    def compose(a, b):
        return {(x, w) for x, y in a for z, w in b if y == z}

    def sandwich(a, b):
        return compose(compose(a, b), a)

    h, z = 33, 32
    full = {(i, i) for i in range(h)}
    base = full - {(z, z)}
    p = base
    for x, y in product(range(16), range(16, 32)):
        g = sandwich(base, compose(full | {(x, z)}, full | {(z, y)}))
        assert g == base | {(x, y)}
        step = sandwich(p, g)
        assert step == p | g and compose(step, step) == step
        r = {(x, x), (y, y)}
        q = sandwich(p, r)
        assert sandwich(r, p) == r and sandwich(r, sandwich(q, step)) == r | {(x, y)}
        p = step
    assert len(p) == 32 + 256
    for h in range(2, 4097):
        loss = 2**((h-2)//31)
        assert loss == (1 if h <= 32 else 2 * 2**((h-33)//31))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请启用断言")
    print(sum((algebra(m) for m in range(5)), Counter()))
    print(simulation())
    relation_image()
    print("256 次添加与限制、2 至 4096 的递推通过")


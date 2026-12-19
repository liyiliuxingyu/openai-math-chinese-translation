"""第 248 篇的独立有限算例。只检验所列范围，不替代论文的一般性证明。"""
from functools import lru_cache
from itertools import product, combinations
from random import Random


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def join(a, b):
    return tuple(x | y for x, y in zip(a, b))


def image(row, b):
    result = 0
    for j in bits(row):
        result |= b[j]
    return result


def times(a, b):
    return tuple(image(row, b) for row in a)


def identity(n):
    return tuple(1 << i for i in range(n))


def star(a):
    # 自反传递闭包。第 k 轮允许以 k 作中间点。
    rows = list(join(identity(len(a)), a))
    for k in range(len(a)):
        for i in range(len(a)):
            if (rows[i] >> k) & 1:
                rows[i] |= rows[k]
    return tuple(rows)


def sandwich(a, b):
    return times(times(a, b), a)


@lru_cache(maxsize=16384)
def mul(a, b):
    f, g, left, right = a
    h, k, lft, rgt = b
    t = times(star(times(lft, right)), h)
    u = times(star(times(right, lft)), g)
    return (times(f, t), times(k, u), join(left, times(times(f, lft), u)),
            join(rgt, times(times(k, right), t)))


def walk(a, b):
    # 不用星号公式，直接遍历（区段、入射方向、标号），只在首次离开时计出口。
    m = len(a[0])
    out = [[0] * m for _ in range(4)]
    for side, label in product(range(2), range(m)):
        seen, stack = set(), [(side, side, label)]
        while stack:
            cell, direction, i = stack.pop()
            if (cell, direction, i) in seen:
                continue
            seen.add((cell, direction, i))
            f, g, left, right = (a, b)[cell]
            for heading, rel in enumerate((f, left) if direction == 0 else (right, g)):
                for j in bits(rel[i]):
                    dest = cell + (1 if heading == 0 else -1)
                    if dest in (0, 1):
                        stack.append((dest, heading, j))
                    else:
                        out[((0, 2), (3, 1))[side][heading]][label] |= 1 << j
    return tuple(map(tuple, out))


@lru_cache(maxsize=8192)
def classes(e):
    ans = {}
    for sign in (0, 1):
        k = star(times(e[2+sign], e[3-sign]))
        p = sandwich(k, e[sign])
        assert times(p, p) == p
        cover = [0] * len(p)
        for i, row in enumerate(p):
            if row >> i & 1:
                c = frozenset(j for j in bits(row) if p[j] >> i & 1)
                left, right = times(e[sign], k), times(k, e[sign])
                rect = tuple(right[i] if r >> i & 1 else 0 for r in left)
                assert ans.setdefault((sign, c), (k, rect)) == (k, rect)
                cover = join(cover, rect)
        assert tuple(cover) == e[sign]
    return ans


@lru_cache(maxsize=65536)
def missing(e, z):
    assert mul(e, z) == z == mul(z, e)
    result = set()
    for (s, c), (k, rect) in classes(e).items():
        u = sandwich(k, z[s])
        flags = {u[i] >> i & 1 for i in c}
        assert len(flags) == 1
        if flags == {0}:
            result.add((s, c))
        else:
            assert join(rect, z[s]) == z[s]
    if not result:
        assert all(join(x, y) == y for x, y in zip(e, z))
    return frozenset(result)


def one_label():
    ds = list(product(((0,), (1,)), repeat=4))
    for x, y in product(ds, repeat=2):
        assert walk(x, y) == mul(x, y)
        for z in ds:
            assert mul(x, mul(y, z)) == mul(mul(x, y), z)
    idem = [e for e in ds if mul(e, e) == e]
    corner = {e: [z for z in ds if mul(e, z) == z == mul(z, e)] for e in idem}
    nested = {e: set(corner[e]) & set(idem) for e in idem}
    transports = chains = 0
    for e in idem:
        assert not missing(e, e)
        for z, w in product(corner[e], repeat=2):
            assert missing(e, mul(z, w)) <= missing(e, z) | missing(e, w)
        # 逐个枚举 J。对所有合格 z 的缺失集先取并，再核对共同上界。
        for u, v in product(ds, repeat=2):
            d = mul(mul(u, e), v)
            if d not in corner:
                continue
            for size in range(len(classes(e)) + 1):
                for selected in combinations(classes(e), size):
                    lost = set()
                    for z in corner[e]:
                        w = mul(mul(u, z), v)
                        if w in corner[d] and missing(e, z) <= set(selected):
                            lost.update(missing(d, w))
                    assert len(lost) <= 2 * size
                    transports += 1
        # 只枚举严格下降步骤，重复同一个元素不改变两侧。
        stack = [(e, frozenset(), 0)]
        while stack:
            d, budget, spent = stack.pop()
            assert spent <= 2 * len(budget)
            chains += 1
            for b in nested[d] - {d}:
                stack.append((b, budget | missing(e, b), spent + len(missing(d, b))))
    return len(idem), transports, chains


def two_labels():
    rng = Random(248)
    def draw():
        return tuple((rng.randrange(4), rng.randrange(4)) for _ in range(4))
    different = merged = lost = 0
    for _ in range(4096):
        a, b, z = draw(), draw(), draw()
        assert mul(a, b) == walk(a, b)
        assert mul(mul(a, b), z) == mul(a, mul(b, z))
        e = a
        while mul(e, e) != e:
            e = mul(e, a)
        x, y = (mul(mul(e, r), e) for r in (b, z))
        assert missing(e, mul(x, y)) <= missing(e, x) | missing(e, y)
        d = x
        while mul(d, d) != d:
            d = mul(d, x)
        different += e != d
        lost += len(missing(e, d))
        for sign, c in classes(d):
            inside = {(s, t) for s, t in classes(e) if s == sign and t <= c}
            assert inside - missing(e, d) or len(inside) >= 2
            merged += len(inside) >= 2
    assert different and merged and lost
    return different, merged, lost


def amplification():
    # h=129。逐步在关系像中核对枢纽与限制，并不假定已构造出抽象半群的提升。
    h, t, hub = 129, 64, 128
    one = identity(h)
    base = one[:-1] + (0,)
    p = base
    for i, j in product(range(t), range(t, 2*t)):
        a, b = list(one), list(one)
        a[i] |= 1 << hub
        b[hub] |= 1 << j
        g = sandwich(base, times(a, b))
        assert g[i] == one[i] | one[j] and g[:i] + g[i+1:] == base[:i] + base[i+1:]
        step = sandwich(p, g)
        assert times(step, step) == step and step == join(p, g)
        r = tuple(bit if k in (i, j) else 0 for k, bit in enumerate(one))
        q = sandwich(p, r)
        assert sandwich(r, p) == r and sandwich(r, sandwich(q, step)) == sandwich(r, g)
        p = step
    def bound(x):
        return 1 << ((x-2)//127)
    for h in range(2, 4097):
        assert bound(h) == (1 if h <= 128 else 2 * bound(h-127))
    assert t == 32 * 2 and 2*t-1 == 127


def source():
    relations = list(product(range(4), repeat=2))
    total = nonempty = 0
    for length in range(4):
        for word in product(relations, repeat=length):
            r = identity(2)
            for a in word:
                r = times(r, a)
            exists = any(all(a[path[i]] & (1 << path[i+1]) for i, a in enumerate(word))
                         for path in product(range(2), repeat=length+1))
            assert exists == any(r)
            nonempty += exists
            total += 1
    return total, nonempty


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("启用断言后运行")
    print("单标号全部 16 个图，幂等元、传递实例、严格链（含单点）", one_label())
    print("双标号 4096 组，严格嵌套、含至少两个旧类的新类、缺失次数", two_labels())
    print("二点集上长度至多为 3 的词数、乘积非空数", source())
    amplification()
    print("4096 次枢纽添加与限制，2 ≤ h ≤ 4096 的递推检查通过")


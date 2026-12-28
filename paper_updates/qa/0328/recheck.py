"""第 328 篇中配对、折叠、转换与尺度估计的有限核查。只用 Python 标准库。"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def pairs(vertices):
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for i in range(1, len(vertices)):
        for rest in pairs(vertices[1:i] + vertices[i + 1:]):
            yield ((a, vertices[i]),) + rest


def matchings(m):
    """奇数阶时先加虚顶点 m。核查所有指定的单对和两对，而非只取固定代表。"""
    match = {tuple((u, v) for u, v in p if v != m)
             for p in pairs(tuple(range(m + m % 2)))}
    counts = Counter()
    joint = Counter()
    for p in match:
        assert len(p) == m // 2 and len(set(sum(p, ()))) == 2 * len(p)
        counts.update(p)
        joint.update(combinations(p, 2))
    assert len(counts) == comb(m, 2)
    assert len(joint) == 3 * comb(m, 4)
    den = m if m % 2 else m - 1
    assert set(counts.values()) == {len(match) // den}
    assert all(F(q, len(match)) == 1 / F(den) for q in counts.values())
    assert all(F(q, len(match)) == 1 / F(den * (den - 2)) for q in joint.values())
    out = []
    for p in sorted(match):
        rep = list(range(m))
        for x, y in p:
            rep[y] = x
        assert len(set(rep)) == m - m // 2
        out.append(rep)
    return out


def check_errors():
    left, right = matchings(8), matchings(9)
    assert (len(left), len(right)) == (105, 945)
    # 两个折叠集、三个不参与折叠的顶点。覆盖自环、同端点和两类四端点碰撞。
    edges = [(0, 1), (0, 2), (1, 2), (3, 4), (5, 6), (7, 17),
             (8, 9), (8, 10), (9, 10), (11, 12), (13, 14), (15, 16),
             (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (16, 18),
             (17, 18), (18, 19), (17, 19)]
    assert len(set(edges)) == len(edges) and all(x < y for x, y in edges)
    for v in range(20):
        nbr = {y if x == v else x for x, y in edges if v in (x, y)}
        assert v >= 17 or len(nbr) <= 2
        assert len(nbr & set(range(8))) <= 2 and len(nbr & set(range(8, 17))) <= 2
    total = [0] * 4
    deleted = 0
    for a, b in product(left, right):
        q = a + [8 + i for i in b] + [17, 18, 19]
        assert len(set(q)) == 20 - 4 - 4
        seen = {}
        err = [0] * 4
        for u, v in edges:
            x, y = q[u], q[v]
            if x == y:
                err[0] += 1
                continue
            cls = seen.setdefault((min(x, y), max(x, y)), [])
            for w, z in cls:
                if u in (w, z) or v in (w, z):
                    err[1] += 1
                elif x < 8 <= y or y < 8 <= x:
                    err[3] += 1
                else:
                    err[2] += 1
            cls.append((u, v))
        assert len(edges) - len(seen) <= sum(err)
        assert sum(err) == err[0] + sum(comb(len(c), 2) for c in seen.values())
        deleted += len(edges) - len(seen)
        for j, x in enumerate(err):
            total[j] += x
    trials = len(left) * len(right)
    means = [F(x, trials) for x in total]
    assert all(means)
    assert means[0] + means[1] <= F(4, 7) * 8
    assert means[2] <= F(16, 35) * 8 and means[3] <= F(16, 49) * 8
    c = F(4, 7) + F(16, 35) + F(16, 49)
    assert c == F(332, 245) and F(deleted, trials) <= sum(means) <= 8 * c < 34
    print("配对组合", trials, "四类误差总数", total, "删除数", deleted)


def lifts():
    # 先枚举每个纤维上进入、离开时所用的原顶点。再试用未经过的孪生点作内部顶点。
    cases = twins = 0
    for n in range(3, 8):
        for bits in product(range(4), repeat=n):
            enter = [2*i + (b >> 1) for i, b in enumerate(bits)]
            leave = [2*i + (b & 1) for i, b in enumerate(bits)]
            rep = [(leave[i-1], enter[i]) for i in range(n)]
            used = set(enter + leave)
            free = [u ^ 1 for u, v in zip(enter, leave) if u == v]
            assert set(free).isdisjoint(used)
            assert len(used) + len(free) == 2*n
            vertices = []
            for i, (u, v) in enumerate(zip(enter, leave)):
                vertices.append(u)
                if u != v:
                    if free:
                        inner = free.pop()
                        twins += 1
                    else:
                        inner = 2*n + i
                    assert inner not in used
                    vertices.extend((inner, v))
            assert len(set(vertices)) == len(vertices) >= n
            walk = set(zip(vertices, vertices[1:] + vertices[:1]))
            assert set(rep) <= walk
            assert len(walk) == n + 2 * sum(u != v for u, v in zip(enter, leave))
            cases += 1
    assert cases == sum(4**i for i in range(3, 8)) and twins
    print("提升", cases, "利用未用孪生点", twins)


def trim():
    trials = 0
    for n in range(1, 101):
        for heavy in (0, 1):
            x = list(range(n + 1))
            removed = {i for i in (0, n) if i % 2 == heavy}
            remain = [i for i in x if i not in removed]
            length = max(0, len(remain) - 1)
            assert n == length + len(removed) and len(removed) <= 2
            if length:
                assert length >= 2 and length % 2 == 0
                assert all(u % 2 != heavy for u in (remain[0], remain[-1]))
            trials += 1
    print("二部图交替路修剪", trials)


def bounds():
    k = 200
    p = 4 * (k + 1)
    theta = F(95, 100)
    top, cut, tau = F(102, 100), F(9, 10), F(74, 100)
    assert 3 * top - 2 * tau - cut == F(68, 100) < tau
    assert 2 * cut - top == F(78, 100) > F(12, 100) == top - cut
    assert 2 * (top - cut) + F(30, 100) == F(54, 100) < cut
    assert F(3, 100) - cut == -F(87, 100)
    assert F(3, 100) + top - F(30, 100) - cut == -F(15, 100)
    assert top * theta**k < F(1, 1000) and theta**(k+1) < F(1, 1000)
    assert F(1, 100) - F(1, 6) == -F(47, 300) and 1 - 7 * F(47, 300) < 0
    assert F(1, 1) / (1 - theta) == 20
    # 短序列用小窗口逐项穷举，实际窗口另构造大幅跳升和夹零的序列。
    count = hops = 0
    trials = [(2, s) for s in product((0, 1, 11), repeat=8) if any(s)]
    for offset in (1, k - 1, k, k + 1):
        for length in (1, 2, 4, 9):
            values = [0] * (3 + length * offset)
            for j in range(length):
                values[2 + j * offset] = (p + 1)**j
            trials.append((k, values))
    for w, s in trials:
        i = next(j for j, x in enumerate(s) if x)
        while True:
            assert s[i] > 0 and sum(s[:i + 1]) <= 2 * (w + 1) * s[i]
            if sum(s[:i + w + 1]) <= 4 * (w + 1) * s[i]:
                break
            j = max(range(i + 1, min(len(s), i + w + 1)), key=s.__getitem__)
            assert i < j <= i + w and s[j] > 2 * s[i]
            assert sum(s[:j + 1]) < (2 * w + 1) * s[j]
            i = j
            hops += 1
        count += 1
    assert count == 6576 and hops > 0
    print("前缀序列", count, "移动", hops, "有理数指数及系数检查通过")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    check_errors()
    lifts()
    trim()
    bounds()

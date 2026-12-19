"""第 260 篇的独立有限例检。只验证给定参数下的结论。"""
from collections import Counter
from itertools import combinations, permutations, product


def arbitrary_tables():
    # A = S = F_2，l = 3。f 在每个顶点任取一个一维线性映射。
    # 对于输入 0 和 1，平移后输出的真值表分别是 beta 和 f XOR beta。
    # good 要求每个顶点都有同色邻点。各点可独立选择坐标。
    def good(table):
        return all(any(table[v] == table[v ^ (1 << j)] for j in range(3))
                   for v in range(8))

    tables = list(product(range(2), repeat=8))
    acceptable = {t for t in tables if good(t)}
    feasible = []
    for f in tables:
        count = 0
        for beta in tables:
            if beta in acceptable and tuple(x ^ y for x, y in zip(f, beta)) in acceptable:
                count += 1
        feasible.append(count)
    # 双重计数。两张合格表唯一确定 (f, beta)。
    assert sum(feasible) == len(acceptable) ** 2
    assert feasible[0] == len(acceptable) == feasible[-1]
    return len(tables) ** 2, min(feasible), max(feasible), sum(feasible)


def stencil():
    # 第 5 节的剩余类与第 8 节的终点搜索。仅测试这两部分的间距假设。
    n = 5
    b = 20 * (n+1)**3
    p = [4*n*n*i + i*i + b*7*2**i for i in range(1, n+1)]
    h = max(p)-min(p)
    delta = [x-y for x, y in permutations(p, 2)]
    assert len({x % b for x in delta} | {0}) == len(delta)+1
    assert min(abs(x-y) for x, y in combinations(delta+[0], 2)) > 2*b+2
    w = 2*h+2
    spacing = 4*(h+w+1)+1
    d = 10*b*spacing+10*(h+w+1)+1
    assert d+(b-1)*spacing+2*h < 3*d
    # 遍历每个槽位差、两种搜索、两侧边界及附近三个同余的位置。
    # 向下舍入到模 b 余数 u，使边界两侧都被取到。
    markers = set()
    for j, displacement in enumerate(delta):
        u = (j*37) % b
        for sign, scale, step in product((-1, 1), (1, 3), (-1, 0, 1)):
            at = sign*(scale*d + u*spacing)
            markers.add(displacement + at - (at-u) % b + step*b)

    def result(t, scale, marker):
        u = (marker-t) % b
        return abs(marker-t) <= scale*d+u*spacing

    shifts = range(-(w//b)*b, w+1, b)
    unstable = 0
    branches = Counter()
    for marker in markers:
        small = [result(t, 1, marker) for t in delta+[0]]
        large = [result(t, 3, marker) for t in delta+[0]]
        assert all(large) or not any(small)
        branches[all(large)] += 1
        for scale, sign in product((1, 3), (-1, 1)):
            if sign*marker < 0:
                continue
            cases = []
            for t in delta:
                u = (marker-t) % b
                r = result(t, scale, marker)
                if any(result(t+v, scale, marker) != r for v in shifts):
                    cases.append(t)
                    assert abs(marker - (t + sign*(scale*d+u*spacing))) <= w
            assert len(cases) <= 1
            unstable += len(cases)
    assert branches[False] and branches[True] and unstable
    return len(markers), len(shifts), branches[True], branches[False], unstable


def common_mismatch():
    # 第 4 节及第 8 节。用每个种子自身的最小短周期重新预测字母。
    d = 5
    length = 3*d*d+1
    starts = tuple(range(7))
    assert length - max(starts) >= d*d
    count = 0
    for period in range(1, d):
        for motif in product(range(2), repeat=period):
            for gap in range(9):
                mismatch = max(starts)+length+gap
                word = tuple(motif[i % period] for i in range(mismatch)) + (1-motif[mismatch % period],)
                found = []
                for t in starts:
                    seed = word[t:t+length]
                    r = next(i for i in range(1, d) if seed[i:] == seed[:-i])
                    found.append(next(k for k in range(t+length, len(word))
                                      if word[k] != seed[(k-t) % r]))
                assert set(found) == {mismatch}
                count += len(found)
    return count


if __name__ == "__main__":
    stats = arbitrary_tables(), stencil(), common_mismatch()
    assert stats == ((65536, 36, 118, 13924), (240, 841, 132, 108, 240), 1890)
    print("tables, stencil, mismatch", stats)


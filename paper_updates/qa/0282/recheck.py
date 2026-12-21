"""第 282 篇的有限复算。概率权重、分点和坐标用整数或有理数，熵用二进制浮点。"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, log2


EPS = 1e-10


def entropy(law):
    total = sum(law.values())
    return sum(w / total * log2(total / w) for w in law.values() if w)


def image(law, f):
    out = Counter()
    for x, w in law.items():
        out[f(x)] += w
    return out


def grid(law, s):
    """按网格平移量的全部断点分段积分，使用半开区间约定。"""
    ends = sorted({0, s} | {(-x) % s for x in law})
    return sum((b-a) / s * entropy(image(law, lambda x: (x+a) // s))
               for a, b in zip(ends, ends[1:]))


def smoothed(law, s):
    """直接对均匀平滑后的密度积分，独立于网格计算。"""
    ends = sorted(set(law) | {x+s for x in law})
    h = 0
    for a, b in zip(ends, ends[1:]):
        f = sum(w for x, w in law.items() if x <= a < x+s) / (s * sum(law.values()))
        if f:
            h -= (b-a) * f * log2(f)
    return h


def examples():
    yield {0: 1}
    for xs in combinations((-7, -3, 0, 1, 4, 9), 3):
        for ws in ((1, 1, 1), (1, 3, 5), (4, 2, 1)):
            yield dict(zip(xs, ws))


def two_points():
    """式 (2.1)–(2.4)、(2.8) 与 (2.13)，含反射、碰撞和非整数尺度比。"""
    calc = gain = 0
    scales = (1, 2, 3, 4, 5, 7, 9, 14, 21)
    for law in examples():
        a = {s: grid(law, s) for s in scales}
        for s in scales:
            assert abs(a[s] - smoothed(law, s) + log2(s)) < EPS
            assert abs(a[s] - grid(image(law, lambda x: 2 - 3*x), 3*s)) < EPS
            assert abs(a[s] - entropy(image(law, lambda x: x // s))) <= 1+EPS
            for z in scales:
                if z >= s:
                    assert a[s]-log2(z/s+2)-EPS <= a[z] <= a[s]+1+EPS
                    if z % s == 0:
                        assert -EPS <= a[s]-a[z] <= log2(z//s)+EPS
                    calc += 1
        for v in scales[1:-1]:
            mix = Counter(law) + image(law, lambda x: x-v)
            b = {s: grid(mix, s) for s in scales}
            delta = 1 - (a[v]-grid(law, 2*v))
            assert abs(b[v]-a[v]-delta) < EPS
            for s, t in product(scales, repeat=2):
                if s < v < t:
                    assert b[s]-b[t]-a[s]+a[t] >= delta-s/v-v/t-EPS
                    if t % s == 0:
                        assert b[s]-b[t] >= a[s]-a[t]-EPS
                    gain += 1
    return calc, gain


def capacity(law, size):
    """分母为总质量。用左右各一份支撑点的二部网络枚举最小割。

    每个可行的边权 w 给出两个方向各 w/2 的流。反过来，两方向的流相加
    即可给出边权。固定左侧在源端的集合后，右侧须在源端的仅为它的邻集。
    """
    xs = list(law)
    w = sum(law.values())
    cap = w
    for side in product((False, True), repeat=len(xs)):
        left = {x for x, keep in zip(xs, side) if keep}
        adjacent = {y for y in xs if any(size <= abs(x-y) < 2*size for x in left)}
        cap = min(cap, w - sum(law[x] for x in left) + sum(law[x] for x in adjacent))
    return Q(cap, w)


def pairs():
    """定义 3.1、式 (3.1)、(3.6)–(3.7) 及几何和常数。"""
    checks = levels = 0
    for p, q in product(range(1, 7), repeat=2):
        assert capacity({0: p, 1: q}, 1) == Q(2*min(p, q), p+q)
    for law in examples():
        caps = {s: capacity(law, s) for s in (1, 2, 4, 8, 16)}
        w = sum(law.values())
        for rho in (1, 2, 4, 8, 16, 32):
            deficit = entropy(law)-entropy(image(law, lambda x: x//rho))
            sums = {0}
            for k in range(1, 6):
                sums = {x+y for x in sums for y in law}
                rhs = log2(len(sums)) + 60000*k**4 * float(sum(c for s, c in caps.items() if s <= 2*rho))
                assert -EPS <= k*deficit <= rhs+EPS
                checks += 1
            for shift in (0, 1, 3):
                groups = image(law, lambda x: (x+shift)//rho)
                mass = defaultdict(Q)
                average = Q()
                for x, y in product(law, repeat=2):
                    h = (x+shift)//rho
                    if x == y or h != (y+shift)//rho:
                        continue
                    prob = Q(law[x]*law[y], w*groups[h])
                    size = 1 << (abs(x-y).bit_length()-1)
                    mass[size] += prob
                    average += abs(x-y)*prob
                assert all(mass[s] <= caps[s] for s in mass)
                assert average <= 2*sum(s*c for s, c in caps.items() if s <= 2*rho)
                levels += 1
    for end in range(24):
        assert sum(2*Q(1, 4)**i for i in range(end+1)) <= Q(8, 3)
    assert 7*20*8 == 1120 and 9*1120 == 10080 and 20160*Q(8, 3) < 60000
    return checks, levels


def blocks():
    """第 4 节。枚举含重复映射、负斜率和不同权重的字，分别按符号和按块复合。"""
    counts = collisions = 0
    symbols = ((Q(1, 2), 0), (Q(-1, 3), 1), (Q(1, 2), 0))
    weights = (1, 3, 2)
    for b, n in ((1, 3), (2, 2), (2, 3), (3, 2)):
        unconditional = Counter()
        given = defaultdict(Counter)
        slopes = {}
        for word in product(range(len(symbols)), repeat=b*n):
            counts += 1
            r, t, weight = Q(1), Q(), 1
            for i in word:
                weight *= weights[i]
                t += r * symbols[i][1]
                r *= symbols[i][0]
            unconditional[r, t] += weight
            t0, r0, types = Q(), Q(1), []
            for j in range(0, len(word), b):
                block = word[j:j+b]
                types.append(tuple(block.count(i) for i in range(len(symbols))))
                v = Q()
                for i in reversed(block):
                    v = symbols[i][0]*v + symbols[i][1]
                t0 += r0*v
                for i, m in enumerate(types[-1]):
                    r0 *= symbols[i][0]**m
            key = tuple(types)
            assert (r0, t0) == (r, t)
            assert slopes.setdefault(key, r) == r
            given[key][t] += weight
        total = sum(unconditional.values())
        assert total == sum(weights)**(b*n)
        collisions += len(symbols)**(b*n) - len(unconditional)
        mean = sum((sum(c.values()) / total) * entropy(c) for c in given.values())
        joint = {(types, t): w for types, c in given.items() for t, w in c.items()}
        ht = entropy({key: sum(c.values()) for key, c in given.items()})
        assert abs(mean - entropy(joint) + ht) < EPS
        assert entropy(unconditional) - ht <= mean+EPS
        assert ht <= n*len(symbols)*log2(b+1)+EPS
    return counts, collisions


def windows():
    """式 (5.5)–(5.11)。按有理深度枚举窗口，独立按起点计数并核对每个保留事件。"""
    D, A, mid, T = 2, Q(3, 2), Q(1), 880
    bands = []
    for n, width in ((8, 4), (42, 8), (160, 16)):
        low = ceil(A*n)-1
        assert low >= 1 and all(low - mid*n - 1 > h for _, _, h in bands)
        bands.append((n, low, low+width))
    assert 2*bands[-1][-1] < T
    retained = multiple = 0
    for diffs in ((Q(1, 2),), (Q(2, 3), Q(4, 3)), (Q(1, 3), Q(2), Q(1, 4)),
                  (Q(1, 8), Q(5, 6), Q(3, 5)), (Q(3, 2), Q(1, 2), Q(3, 2))):
        sigma = [0]
        for j in range(T):
            sigma.append(sigma[-1]+diffs[j % len(diffs)])
        got = Counter()
        for L in range(1, T+1):
            items = []
            for i, (n, low, high) in enumerate(bands):
                for start in range(0, T//(2*D)+1, n):
                    depth = L-ceil(sigma[start])
                    if not low <= depth <= high or sigma[start+n]-sigma[start] > mid*n:
                        continue
                    assert L-ceil(sigma[start+n]) >= low-mid*n-1
                    items.append((start, start+n, i))
                    got[i, start, depth] += 1
            items.sort()
            if len({i for _, _, i in items}) > 1:
                multiple += 1
            for (a, b, i), (c, d, j) in zip(items, items[1:]):
                assert b <= c and i >= j and (i == j or b < c)
            assert sum(b-a for a, b, _ in items) <= T
            retained += len(items)
        expected = Counter()
        for i, (n, low, high) in enumerate(bands):
            for j in range(T//(2*D*n)+1):
                a = j*n
                if sigma[a+n]-sigma[a] <= mid*n:
                    for ell in range(low, high+1):
                        assert 1 <= ell+ceil(sigma[a]) <= T
                        expected[i, a, ell] += 1
        assert expected == got
    assert multiple
    return retained, multiple


if __name__ == "__main__":
    print("尺度比较和两点增益", two_points())
    print("和集估计与同单元耦合", pairs())
    print("映射复合与合并的碰撞项", blocks())
    print("保留窗口数与同时出现不同尺度带的目标数", windows())


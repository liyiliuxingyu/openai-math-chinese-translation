"""第 283 篇的有限例算。只用整数和有理数，不涉及轨道模拟或一般性证明。"""
from fractions import Fraction as Q
from itertools import permutations, product


def gluing():
    """式 (2.4)–(2.5)。三个单元素族，两个内分点都允许并列取极小。"""
    samples = ties = 0
    centers = (0, 1, 2)
    cuts = (0, Q(1, 2), Q(3, 2), 2)
    for n in range(1, 7):
        h = Q(1, 2) ** (8 * n)
        shifts = [0, -Q(1, 2) ** (4 * n), -Q(1, 2) ** (4 * n) - Q(1, 2) ** (12 * n)]
        assert shifts[1] ** 2 == h
        assert (shifts[2] - shifts[1]) ** 2 == h ** 3
        for k in range(17):
            p = Q(k, 8)
            x = Q(1, 2) ** (n * k)
            assert x ** 8 == h ** k
            vals = [t * x + b for t, b in zip(centers, shifts)]
            active = [j for j in range(3) if vals[j] == min(vals)]
            assert active == [j for j in range(3) if cuts[j] <= p <= cuts[j + 1]]
            assert all(abs(p - centers[j]) < Q(3, 4) for j in active)
            samples += 1
            ties += len(active) == 2
    assert ties == 12
    return samples, ties


def dot(r, u):
    return sum(a * b for a, b in zip(r, u))


def cut_sum():
    """在四个格点的有向循环、两个分支、自环和空图上比较式 (3.5)、(3.10)、(3.11)。"""
    vertices = tuple(product((0, 1), repeat=2))
    directions = {(a - x, b - y) for a, b in vertices for x, y in vertices if (a, b) != (x, y)}
    slopes = tuple(product((-1, 0, 1), repeat=2))
    gap = min([1] + [Q(abs(dot(r, v)), 2) for r in slopes for v in directions if dot(r, v)])
    assert gap == Q(1, 2)
    h = Q(1, 256)
    scale = Q(1, 16)
    assert scale ** 2 == h
    graphs = [(), ((0, 0),), ((0, 2), (2, 0), (1, 3), (3, 1))]
    for order in permutations((1, 2, 3)):
        path = (0,) + order + (0,)
        graphs.append(tuple(zip(path, path[1:])))
    signs = ncuts = comparisons = positive = 0
    for r in slopes:
        tol = min([Q(1, 2)] + [Q(abs(dot(r, v)), 2 * sum(map(abs, v)))
                              for v in directions if dot(r, v)])
        levels = [dot(r, u) for u in vertices]
        heights = sorted(set(levels))
        for shift in product((-1, 0, 1), repeat=2):
            p = tuple(a + Q(b, 8) for a, b in zip(r, shift))
            if max(map(abs, p)) > 1:
                continue
            assert max(Q(abs(b), 8) for b in shift) < tol
            for v in directions:
                if dot(r, v):
                    assert dot(p, v) * dot(r, v) > 0 and abs(dot(p, v)) >= gap
                    signs += 1
            weights = [Q(1, 2) ** int(8 * dot(p, u)) for u in vertices]
            for i, j in permutations(range(4), 2):
                if levels[i] < levels[j]:
                    assert weights[j] <= scale * weights[i]
            for edges in graphs:
                rates = [1 + (i + 2 * j) % 3 for i, j in edges]
                assert not rates or scale * sum(rates) < min(rates)
                flow = [(levels[i], levels[j], k * weights[i]) for (i, j), k in zip(edges, rates)]
                direct = sum((b - a) * w for a, b, w in flow)
                via_cuts = 0
                for s, t in zip(heights, heights[1:]):
                    up = [w for a, b, w in flow if a <= s < b]
                    down = [w for a, b, w in flow if b <= s < a]
                    if down:
                        assert up and min(up) > sum(down)
                    net = sum(up) - sum(down)
                    assert (net > 0) == bool(up or down)
                    assert net >= 0
                    via_cuts += (t - s) * net
                    ncuts += 1
                assert via_cuts == direct
                assert (direct > 0) == any(a != b for a, b, w in flow)
                positive += direct > 0
                comparisons += 1
    return signs, ncuts, comparisons, positive


def one_sided():
    """式 (3.13)。并列极小值右导数取活动斜率之最小值。"""
    count = 0
    for a, b, c in product(range(-4, 5), repeat=3):
        def f(t):
            return min(a * t, b * t, c * t + 1)
        t = Q(1, 16)
        assert (f(t) - f(0)) / t == min(a, b)
        assert (f(0) - f(-t)) / t == max(a, b)
        count += 1
    return count


def scales():
    """式 (4.2)。写 h=2^(-u)，检验截断方向、首次到达及到达后的不动性。"""
    count = 0
    for bound in range(1, 17):
        for start in range(bound, 129):
            u = Q(start)
            j = 0
            while u > bound:
                v = max(u / 2, bound)
                assert u / 2 <= v < u
                u = v
                j += 1
            assert u == bound and max(u / 2, bound) == bound
            assert start <= bound * 2 ** j
            assert not j or start > bound * 2 ** (j - 1)
            count += 1
    return count


if __name__ == "__main__":
    print("仿射拼接、分点并列", gluing())
    print("符号、切口、加权和、严格正值", cut_sum())
    print("单侧导数、尺度迭代", one_sided(), scales())


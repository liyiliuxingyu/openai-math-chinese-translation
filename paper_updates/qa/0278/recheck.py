"""第 278 篇选定等式的有限模型检查，不能验证无限极限或多重混合定理。"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def witness():
    """第 2 节。真子族独立时，直接比较中心化乘积和原始偏差。"""
    count = 0
    for k, sign in product(range(3, 8), (-1, 1)):
        rows = [v + (sign*prod(v),) for v in product((-1, 1), repeat=k-1)]
        for j in range(k):
            assert len({r[:j] + r[j+1:] for r in rows}) == 2**(k-1)
        scales = [Q(i+1, 2*k) for i in range(k)]
        h = [[Q(1, 2) + w*x for w, x in zip(scales, row)] for row in rows]
        means = [sum(col)/len(h) for col in zip(*h)]
        gap = sum(map(prod, h))/len(h) - prod(means)
        centered = [[v-m for v, m in zip(row, means)] for row in h]
        assert gap == sum(map(prod, centered))/len(h) == sign*prod(scales)
        assert all(0 <= v <= 1 for row in h for v in row)
        assert sign*gap > 0
        count += 1
    return count


def local():
    """式 (5)。从联合分布分别求取左侧和两个单独条件核，枚举有限支集。"""
    joint, left, right = (defaultdict(Counter) for _ in range(3))
    # E 是两个比特。条件于 E，两个 O 各取四个值，A 是与本地参数有关的二值观测。
    for e, f, x, y in product(range(2), range(2), range(4), range(4)):
        a, b = (x+e) % 2, (y+f) % 2
        wx = Q(1+x+e, 10+4*e)
        wy = Q(4-y+2*f, 10+8*f)
        prob = Q(1+e+2*f+2*a+3*b, 10)
        for t, rate in enumerate((1-prob, prob)):
            w = wx*wy*rate/4
            joint[e, f, a, b, t][x, y] += w
            left[e, a][x] += w
            right[f, b][y] += w
    assert sum(v.total() for v in joint.values()) == 1
    count = 0
    for (e, f, a, b, t), v in joint.items():
        l, r = left[e, a], right[f, b]
        assert v.total() > 0
        for x, y in product(range(4), repeat=2):
            assert v[x, y]/v.total() == (l[x]/l.total())*(r[y]/r.total())
            count += 1
    return count


def rectangles():
    """式 (22)–(23)。给每个单元格换坐标后由经验条件分布构造算子矩阵。"""
    count = 0
    for n in (2, 3, 5):
        alphabet = range(n)
        # 均匀选取所有行和、列和均为零的三阶方阵，再逐格更换记号。
        data = defaultdict(Counter)
        for z, c, x, u in product(alphabet, repeat=4):
            d, y = -z-c, -z-x
            v, w = -x-u, -c-u
            raw = [z, c, d, x, u, v, y, w, -v-d]
            assert all(sum(raw[i::3]) % n == 0 and sum(raw[3*i:3*i+3]) % n == 0
                       for i in range(3))
            values = [(r*(-1 if i in (1, 5, 6) else 1) + i*i) % n
                      for i, r in enumerate(raw)]
            z, c, d, x, a, b, y, g, h = values
            data[z, c, d, x, y][a, b, g, h] += 1
        assert len(data) == n**3

        def operator(law, target, source):
            mat = [[0 for _ in alphabet] for _ in alphabet]
            for row, weight in law.items():
                mat[row[target]][row[source]] += weight
            assert all(sum(r) == 1 for r in mat)
            assert all(sum(r) == 1 for r in zip(*mat))
            return tuple(map(tuple, mat))

        def adjoint(a):
            return tuple(zip(*a))

        def compose(a, b):
            return tuple(tuple(sum(i*j for i, j in zip(r, s)) for s in adjoint(b))
                         for r in a)

        seen = {}
        for (_, c, d, x, y), law in data.items():
            f, g, k, m = [operator(law, i, j) for i, j in ((0, 1), (2, 3), (0, 2), (1, 3))]
            for idx, (value, mat) in enumerate(zip((x, y, c, d), (f, g, k, m))):
                assert seen.setdefault((idx, value), mat) == mat
            assert compose(f, m) == compose(k, g)
            assert compose(adjoint(f), k) == compose(m, adjoint(g))
            count += 1
        assert len(seen) == 4*n
        if n > 2:
            assert any(mat != adjoint(mat) for mat in seen.values())
    return count


def transitions():
    """第 5 节。两点参数和五个标号，比较正反两个转移及其值域。"""
    points = list(product(range(2), range(5)))

    def kernel(f, r=1):
        a = pow(2, r, 5)
        return {(u, i): (f[0, a*i % 5]+f[1, a*i % 5])/2 for u, i in points}

    count = 0
    for a in points:
        e = {z: Q(a == z) for z in points}
        f = kernel(e)
        for b in points:
            assert f[b] == kernel({z: Q(b == z) for z in points}, -1)[a]
        for r in (1, -1):
            # (47)，(50)
            assert kernel(kernel(kernel(e, r)), -r) == f
            count += 1
        v = kernel(f, -1)
        assert kernel(kernel(e, -1)) == v == kernel(e, 0)
        assert kernel(v, 0) == v
        # (51) 的 F 取为上面的 f
        g = kernel(f)
        for (u, i), w in product(points, range(2)):
            assert f[w, 2*i % 5] == g[u, i]
    # (49)，用单点块和由正负两点组成的块，正向时间乘 2，G 乘 3。
    blocks = (frozenset([0]), frozenset([1, 4]), frozenset([2, 3]))
    for partition in (blocks, tuple(frozenset([i]) for i in range(5))):
        for r, block in product(range(-6, 7), partition):
            shifted = {pow(3, r, 5)*i % 5 for i in block}
            assert shifted in partition
            assert {pow(2, r, 5)*i % 5 for i in shifted} == block
    return count


def telescoping():
    """第 8 节。在十一点均匀空间上核对平移后的指标函数乘积之差。"""
    count = 0
    for k in range(3, 6):
        n = 11
        sets = [{x for x in range(n) if (x*(i+1)+2*i) % n < n-2-i}
                for i in range(k)]
        for r in product(range(3), repeat=k):
            def mass(s):
                return Q(sum(all((x+i*i+s[i]) % n in sets[i] for i in range(k))
                             for x in range(n)), n)
            a = mass(r)
            b = mass([0]*k)
            bound = sum(Q(len({(x-r[i]) % n for x in s} ^ s), n)
                        for i, s in enumerate(sets))
            assert abs(a-b) <= bound
            count += 1
    return count


if __name__ == "__main__":
    print("中心化及变号", witness())
    print("局部条件核", local())
    print("条件矩形与伴随方向", rectangles())
    print("转移与部分酉算子", transitions())
    print("平移与乘积差估计", telescoping())

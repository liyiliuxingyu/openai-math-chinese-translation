"""第 310 篇的有限有理数实例。不判定渐近估计或一般定理的真伪。"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product


def incidence(m, n):
    """格点单位距离图上直接求和，保留同一端点重复抽到的情形。"""
    points = list(product(range(m), range(n)))
    nb = {q: [p for p in points if sum((a-b)**2 for a, b in zip(p, q)) == 1]
          for q in points}
    size = sum(map(len, nb.values()))
    mu = {q: Q(len(v), size) for q, v in nb.items()}
    law, edge, pairs = {}, Counter(), Counter()
    for q, v in nb.items():
        for p, r in product(v, repeat=2):
            w = mu[q] / len(v)**2
            assert w == Q(1, size * len(v))  # (2.11)
            law[p, q, r] = w
            edge[p, q] += w
            pairs[p, r] += w
    assert sum(law.values()) == 1 and len(edge) == size
    assert set(edge.values()) == {Q(1, size)}
    assert sum(pairs[p, p] for p in points) == Q(len(nb), size)  # (2.17)
    for p, r in permutations(points, 2):
        assert pairs[p, r] <= Q(2, size * min(map(len, nb.values())))  # (2.16)

    for history in (lambda p: 0, lambda p: p[0] % 2,
                    lambda p: (p[0] % 2, p[1]), lambda p: p):
        groups = defaultdict(list)
        for p in points:
            groups[history(p)].append(p)
        posterior = {}
        exact = 0
        for group in groups.values():
            mass = sum(mu[x] for x in group)
            exact += sum(mu[x]**2 for x in group) / mass
            for p in group:
                posterior[p] = {x: mu[x] / mass for x in group}
        # 同一段历史下重抽一个点，并在原点处独立抽取两个邻点。
        joint, qpair = Counter(), Counter()
        for p in points:
            for x, a in posterior[p].items():
                for i, j in product(nb[p], repeat=2):
                    weight = mu[p] * a / len(nb[p])**2
                    joint[x] += weight
                    qpair[p, i, j] += weight
        assert joint == mu and sum(qpair.values()) == 1
        assert all(w == law[i, p, j] for (p, i, j), w in qpair.items())
        assert sum(mu[p]*posterior[p][p] for p in points) == exact
        assert exact <= len(groups) * max(mu.values())  # (3.13)–(3.14)
        # 二维向量取格点坐标，分别从两端点及中心条件分布计算 (3.11)。
        lhs = rhs = 0
        for k in (0, 1):
            u = {p: p[k] - sum(w*x[k] for x, w in posterior[p].items())
                 for p in points}
            assert all(sum(mu[p]*u[p] for p in group) == 0
                       for group in groups.values())
            lhs += sum(w*u[p]*u[r] for (p, r), w in pairs.items())
            rhs += sum(mu[q]*(sum(u[p] for p in v) / len(v))**2
                       for q, v in nb.items())
        assert lhs == rhs >= 0
    return size, len(law)


def intervals():
    """交长不受开闭端点影响。对阶梯尾函数另验原子恰在端点的情形。"""
    delta = Q(1, 100)
    lam = delta**2 / 2
    count = 0
    for left, right in combinations(range(-5, 6), 2):
        def overlap(x, y):
            return max(0, min(y, right) - max(x, left))

        for b, gap, t in product(range(-3, 4), range(5), range(6)):
            c = b + gap
            a = overlap(b-t, b) + overlap(c, c+t)
            gain = max(0, (1-lam)*2*t + 2*lam*a - 2*t)
            assert gain <= lam*(right-left)*(left < b <= c < right)  # (5.11)
            count += 1

    accepted = 0
    for weights in ((49, 1, 1, 49), (50, 0, 0, 50), (49, 2, 0, 49),
                    (48, 1, 2, 49), (25, 25, 25, 25)):
        atoms = dict(zip((-3, -1, 1, 3), weights))
        for a, b in combinations(range(-4, 5), 2):
            for closed_left, closed_right in product((False, True), repeat=2):
                # 每个常值区间取中点，同时直接检验所有包含的整数点。
                samples = range(2*a + int(not closed_left),
                                2*b + int(closed_right))
                tails = [Q(sum(w for x, w in atoms.items() if 2*x > u), 100)
                         for u in samples]
                if all(abs(p-Q(1, 2)) <= delta for p in tails):
                    assert Q(sum(w for x, w in atoms.items() if a < x < b), 100) <= 2*delta
                    accepted += 1  # (5.12)
    assert accepted > 0
    for i in range(1001):
        p = Q(i, 1000)
        c = 1+lam if abs(p-Q(1, 2)) <= delta else 1-lam
        u = p**2 + (1-p)**2
        assert c*u-2*p*(1-p) == (2*p-1)**2 + (c-1)*u >= lam/2  # (6.7)
    return count, accepted


def labels():
    states = list(product(range(4), range(3)))
    crosses = {}
    for a, b in states:
        crosses[a, b] = {(i, j) for i, j in states if (a == i) != (b == j)}
        for i, j in states:
            dot = (i == a) + (j == b) - 2*((i, j) == (a, b))
            assert dot == int((i, j) in crosses[a, b])
    for (a, b), (c, d) in permutations(states, 2):
        actual = crosses[a, b] & crosses[c, d]
        if a == c:
            assert actual == {(a, j) for j in range(3) if j not in (b, d)}
        elif b == d:
            assert actual == {(i, b) for i in range(4) if i not in (a, c)}
        else:
            assert actual == {(a, d), (c, b)}  # (6.4)–(6.5)
    count = 0
    for p, q, r in product(states, repeat=3):
        for minor, y, z in product((0, 1), repeat=3):
            # 多数比特对应的共享坐标编号为 minor，设其中占优势的标号为 0。
            x, u, v = (int(s[minor] != 0) for s in (p, q, r))

            def bad(i, j, bit):
                return int(j not in crosses[i] or i[1-bit] != j[1-bit])

            a, b = bad(p, q, y), bad(p, r, z)
            pos = 2*x*(y == z == minor and q[minor] == r[minor])
            assert pos-abs(y-z) >= 2*x-3*(u+v+a+b)  # (7.3)
            # 现在以 p 为共同中心，q、r 为两端。逐层核对 (7.8)–(7.9) 的被积式。
            sign = 2*minor-1
            assert abs(y-z-sign*(u-v)) <= 2*(u*x+v*x+a+b)
            assert abs(y-z) >= u+v-2*(u*v+u*x+v*x+a+b)
            count += 1
    return count


def algebra():
    values = [Q(i, 2) for i in range(-8, 9) if i]
    for x, y, z in permutations(values, 3):
        det = (1/y-1/x)*(z-x) - (1/z-1/x)*(y-x)
        assert det == (x-y)*(x-z)*(y-z)/(x*y*z) != 0  # (4.15)
    for x, y in product(values, repeat=2):
        assert (x-y)*(1/x-1/y) == 2-x/y-y/x  # (7.13)
    # 四条边各有自己的误差，端点上的剖面项在交错和中抵消。
    err = (Q(1, 7), Q(-2, 9), Q(-4, 5), Q(-2, 11))
    for p, q, r, s in product(values[::3], repeat=4):
        g = (r-p+err[0], s-q+err[1], s-p+err[2], r-q+err[3])
        alt = g[0]+g[1]-g[2]-g[3]
        assert alt == err[0]+err[1]-err[2]-err[3]
        assert abs(alt) <= sum(map(abs, err))
    for b, z, a in product(values, repeat=3):
        t = z/a
        length = (z-a)*(b/z-b/a)
        assert length == -b*(t-1)**2/t  # (8.15)
        assert (4-2*b)**2-4*b*b == 16*(1-b)
        assert (4-length)*t == b*t*t+(4-2*b)*t+b
        if b == 1:
            assert length*(length-4) == ((t*t-1)/t)**2
    return len(values)


if __name__ == "__main__":
    print("格点图（有向边、楔形）", [incidence(*dims) for dims in ((3, 3), (4, 5), (5, 6))])
    print("区间组、满足假设的原子分布与区间组合", intervals())
    print("三状态与比特组合", labels())
    print("行列式及代数恒等式所用的非零有理数个数", algebra())

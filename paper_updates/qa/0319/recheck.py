"""第 319 篇独立有限算例。使用整数与有理数，不验证一般证明或复杂度。"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod


def distance(x, y):
    return max(abs(a-b) for a, b in zip(x, y))


def profiles():
    # 倍增后取两点的中点为 q。使用两倍坐标，再按四分之一移动。
    count = 0
    for points in (((0,),), ((0,), (2,), (7,)), ((0,), (0,), (4,)),
                   ((0, 0), (1, 0), (0, 1), (1, 1))):
        d = [[sum(abs(i-j) for i, j in zip(x, y)) for y in points] for x in points]
        R = 2*max(map(max, d)) + 1
        n = len(points)
        rows = [[d[i % n][j % n] if (i < n) == (j < n) else R-d[i % n][j % n]
                 for j in range(2*n)] for i in range(2*n)]
        for i, j, k in product(range(2*n), repeat=3):
            assert rows[i][j] <= rows[i][k]+rows[k][j]
            assert distance(rows[i], rows[j]) == rows[i][j]
        for v, w in combinations_with_replacement(rows, 2):
            q = [x+y for x, y in zip(v, w)]
            for i in range(n):
                start = [2*x for x in rows[i]]
                end = [2*x for x in rows[i+n]]
                radius = distance(start, q)
                assert radius == q[i] and distance(end, q) == 2*R-radius == q[i+n]
                for direction, goal in ((-1, start), (1, end)):
                    for t in range(5):
                        y = [(4-t)*x+t*z for x, z in zip(q, goal)]
                        step = distance([4*x for x in q], y)
                        assert step == t*distance(q, goal)
                        assert distance([4*x for x in start], y) == 4*radius+direction*step
                        count += 1
    return count


def components(n, edges):
    a = list(range(n))
    for i, j in edges:
        a = [a[i] if k == a[j] else k for k in a]
    return a


def partitions(k):
    if k == 1:
        yield (0,)
        return
    for p in partitions(k-1):
        for v in range(max(p)+2):
            yield p+(v,)


def uncrossing():
    edges = list(combinations(range(5), 2))
    ps = list(partitions(5))
    assert len(ps) == 52
    pairs = equal = 0
    for p, q in product(ps, repeat=2):
        meet = list(zip(p, q))
        join = components(5, [(i, j) for i, j in edges if p[i] == p[j] or q[i] == q[j]])
        a, b, c, d = [len(set(v)) for v in (p, q, meet, join)]
        assert c+d >= a+b
        loss = [(p[i] != p[j])+(q[i] != q[j])-(meet[i] != meet[j])-(join[i] != join[j])
                for i, j in edges]
        assert min(loss) >= 0
        if c > max(a, b):
            assert d < min(a, b) and c*c+d*d > a*a+b*b
            equal += int(c+d == a+b and not any(loss))
        pairs += 1
    assert equal > 0
    return pairs, equal


def ramp():
    count = 0
    for m in (1, 6, 100, 10**8):
        k = Q(1, m+1)
        t = k/32
        for i, j in product(range(33), range(17)):
            p, y = Q(i, 16), Q(j, 16)
            u = max(0, p-1)
            a = k+min(1, u+t*(5*y-4)) if u else k
            nxt = ((1-t)*p+6*t*y)/(1+t)
            assert nxt >= p+t*(5*y-4)
            assert k+max(0, min(2, nxt)-1) >= a >= 7*k/8
            count += 1
    return count


def det(m):
    a, b, c = m
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def trees():
    edges = list(combinations(range(4), 2))
    spanning = [t for t in combinations(range(6), 3)
                if len(set(components(4, [edges[i] for i in t]))) == 1]
    assert len(spanning) == 16
    cols = [[(u == j)-(v == j) for j in range(3)] for u, v in edges]
    cases = 0
    for costs in product(range(3), repeat=6):
        mst = min(sum(costs[i] for i in t) for t in spanning)
        integral = 0
        for a in (1, 2):
            active = [e for e, c in zip(edges, costs) if c < a]
            integral += len(set(components(4, active)))-1
        assert mst == integral
        w = [i+1 for i in costs]
        terms = [prod(w[i] for i in t) for t in spanning]
        gram = [[sum(s*x[i]*x[j] for s, x in zip(w, cols)) for j in range(3)]
                for i in range(3)]
        D = det(gram)
        assert D == sum(terms)
        # 单边权值增加一，行列式关于该权值仿射。与树分布边际相比较。
        for k, c in enumerate(cols):
            plus = [[gram[i][j]+c[i]*c[j] for j in range(3)] for i in range(3)]
            assert w[k]*(det(plus)-D) == sum(s for s, t in zip(terms, spanning) if k in t)
        cases += 1
    return cases


def rational_padding():
    pivots = 0
    for a, b in product([*range(1, 21), 2**111+17], repeat=2):
        u = a*b
        r = Q(0)
        k = 0
        while u:
            u, digit = divmod(u, 4)
            r += digit*Q(2**k, b)**2
            k += 1
        assert r == Q(a, b)
        pivots += 1
    # 两个有理数据列。补足矩阵为 diag(4/5,12/13) 右乘一个有理旋转。
    a = [(Q(3, 5), 0, 0, 0), (0, Q(5, 13), 0, 0)]
    v = [(Q(12, 25), Q(48, 65)), (-Q(16, 25), Q(36, 65))]
    padding = [tuple(x/2 for x in col)+(Q(t*(j == 0), 2), Q(t*(j == 1), 2))
               for j, col in enumerate(v) for t in (1, 1, -1, -1)]
    for i, j in product(range(4), repeat=2):
        assert sum(c[i]*c[j] for c in a+padding) == int(i == j)
    cases = 0
    for signs in product((-1, 1), repeat=8):
        d0 = [Q(sum(signs[k:k+4]), 4) for k in (0, 4)]
        for i, j in product(range(2), repeat=2):
            assert sum(s*c[i+2]*c[j+2] for c, s in zip(padding, signs)) == (i == j)*d0[i]
            assert sum(s*c[i]*c[j] for c, s in zip(padding, signs)) == sum(
                z*c[i]*c[j] for z, c in zip(d0, v))
        cases += 1
    return pivots, cases


def reductions():
    edges = list(combinations(range(4), 2))
    cuts = [[i for i, (u, v) in enumerate(edges) if ((mask >> u) ^ (mask >> v)) & 1]
            for mask in range(1, 8)]
    binary = fractional = 0
    for c in product((0, 1, 3, 2**130+37), repeat=6):
        weights = [sum(c[i] for i in cut) for cut in cuts]
        k = min(weights)
        if not k:
            continue
        a = [32*min(x, k)//k for x in c]
        assert sum(a) < 4**4 and all(not x or y > 0 for x, y in zip(a, c))
        for cut, w in zip(cuts, weights):
            y = sum(a[i] for i in cut)
            assert y >= 28 and k*y <= 32*w
        binary += 1
    # 分数权重以 1/64 为单位，包含舍入为零的正数及超过一的坐标。
    for c in product((0, 1, 32, 64, 160), repeat=6):
        weights = [sum(c[i] for i in cut) for cut in cuts]
        if min(weights) < 64:
            continue
        a = [min(x, 64)//2 for x in c]
        for cut, w in zip(cuts, weights):
            y = sum(a[i] for i in cut)
            assert 28 <= y and 2*y <= w
        for prices in ((0,)*6, (2, 0, 1, 37, 6, 9)):
            assert 2*sum(x*p for x, p in zip(a, prices)) <= sum(x*p for x, p in zip(c, prices))
        fractional += 1
    return binary, fractional


def scalar_bounds():
    # 附录 A 的标量界。用三次幂消去正数 r 的分数指数。
    count = 0
    for i, j, k in product(range(-16, 17), range(1, 7), range(1, 7)):
        x, u, v = Q(i, 17), Q(j, 7), Q(k, 7)
        r = 1-x*x
        alpha = 1-2*x*v/(3*(1+x))
        beta = 1+2*x*u/(3*(1-x))
        ab = alpha*beta
        s = Q(2, 3)*(1+x*x/3)  # k_i r^(5/3)
        assert Q(2, 3) <= ab <= 2/r
        assert (3*s)**3 >= ab**3*r**4 >= ab**3*r**5
        assert 8*r <= 27*ab**3
        assert (2*abs(x)/3)**3*r*r <= s**3 and 8*x*x <= 9*s
        assert (u*v)**3*r*r <= 1
        left = (1+x)**2*u*u*alpha/beta
        right = (1-x)**2*v*v*beta/alpha
        assert left**3 <= 27*r and right**3 <= 27*r
        count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('须启用断言')
    for test in (profiles, uncrossing, ramp, trees, rational_padding, reductions, scalar_bounds):
        print(test.__name__, test())

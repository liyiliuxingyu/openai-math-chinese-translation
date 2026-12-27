"""第 320 篇的独立有限算例。不验证一般证明或渐近估计。"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def selected(mask, items):
    return [x for i, x in enumerate(items) if mask >> i & 1]


def compression():
    # 三元底集上的子集及集合族均用位掩码，概率用精确分数。
    universe = range(8)
    count = gains = strict = small = 0

    def weights(p):
        return [p**i.bit_count() * (1-p)**(3-i.bit_count()) for i in universe]

    def satisfies(S, family):
        return any(S & t == t for t in family)

    for r in (Q(1, 10), Q(1, 4), Q(1, 2), Q(2, 3)):
        w, wt, ws = (weights(1-(1-r)**k) for k in (1, 2, 32))
        assert sum(w) == sum(wt) == sum(ws) == 1
        for s in range(1, 4):
            ts = [t for t in universe if 1 <= t.bit_count() <= s]
            for mask in range(1, 1 << len(ts)):
                R, A = selected(mask, ts), []
                prob = 0
                for t in R:
                    hit = [z for z in universe if z & t == t]
                    den = sum(w[z] for z in hit)
                    num = sum(w[z] for z in hit if satisfies(z, A))
                    assert den == r**t.bit_count()
                    if 2*num < den:
                        A.append(t)
                        new = sum(w[z] for z in universe if satisfies(z, A))
                        assert new-prob == den-num > r**s/2
                        prob = new
                        gains += 1
                assert 0 < len(A) < 2/r**s
                strict += len(A) < len(R)
                mean = 0
                for S in universe:
                    f = sum(w[z] for z in universe if satisfies(z | S, A))
                    if satisfies(S, R):
                        assert 2*f >= 1
                    mean += w[S]*f
                x, xs = [sum(v[z] for z in universe if satisfies(z, A)) for v in (wt, ws)]
                assert mean == x >= r**s and xs >= 1-(1-x)**16
                if 16*x <= 1:
                    assert xs >= 8*x
                    small += 1
                else:
                    assert Q(3, 8)*xs > Q(1, 8)
                count += 1
    assert strict and small
    return count, gains, strict, small


def matching():
    feasible = 0
    assignments = list(permutations(range(4), 3))
    for row in product(range(16), repeat=3):
        hall = True
        for mask in range(1, 8):
            neighbors = 0
            for r in selected(mask, row):
                neighbors |= r
            hall &= neighbors.bit_count() >= mask.bit_count()
        direct = any(all(r >> j & 1 for r, j in zip(row, a)) for a in assignments)
        assert hall == direct
        feasible += direct
    return 16**3, feasible


def adjacent(vertices, edges):
    return {v: {w for w in vertices if (min(v, w), max(v, w)) in edges}
            for v in vertices}


def graph_checks():
    V = set(range(5))
    pairs = list(combinations(sorted(V), 2))
    subsets = [set(selected(mask, sorted(V))) for mask in range(1, 32)]
    splits = parity = layers = 0
    for mask in range(1 << len(pairs)):
        E = set(selected(mask, pairs))
        N = adjacent(V, E)
        d = max(min(len(N[v] & S) for v in S) for S in subsets)
        order, rest = [], V.copy()
        while rest:
            v = min(rest, key=lambda x: (len(N[x] & rest), x))
            order.insert(0, v)
            rest.remove(v)
        assert max(len(N[v] & set(order[:i])) for i, v in enumerate(order)) == d
        for m in range(1, 6):
            parts = [set() for _ in range(m)]
            for i, v in enumerate(order):
                for j, u in enumerate(sorted(N[v] & set(order[:i]))):
                    parts[j % m].add((min(u, v), max(u, v)))
            assert sum(map(len, parts)) == len(E) and set.union(*parts) == E
            for P in parts:
                M = adjacent(V, P)
                assert max(len(M[v] & set(order[:i])) for i, v in enumerate(order)) <= (d+m-1)//m
                if m == d:
                    depth, colors = {}, [set(), set()]
                    for i, v in enumerate(order):
                        earlier = M[v] & set(order[:i])
                        if not earlier:
                            depth[v] = 0
                        else:
                            u, = earlier
                            depth[v] = depth[u]+1
                            colors[depth[u] % 2].add((min(u, v), max(u, v)))
                    assert set.union(*colors) == P and not colors[0] & colors[1]
                    for color in colors:
                        stars = adjacent(V, color)
                        assert all(min(len(stars[u]), len(stars[v])) == 1 for u, v in color)
                        parity += 1
            splits += 1
        rest = {v for v in V if N[v]}
        if d:
            while rest:
                low = {v for v in rest if len(N[v] & rest) <= 4*d}
                assert 2*len(low) >= len(rest)
                S = set()
                for v in sorted(low):
                    if not N[v] & S:
                        S.add(v)
                assert S and 2*(4*d+1)*len(S) >= len(rest)
                rest -= S
                assert all(not N[v] & S and len(N[v] & rest) <= 4*d for v in S)
                layers += 1
        Y = {v for v in V if len(N[v])**2 > len(V)}
        initial = len(Y)
        while any(len(N[v] & Y) > 2*d for v in V-Y):
            Y.add(min(v for v in V-Y if len(N[v] & Y) > 2*d))
        assert len(Y) <= 2*initial
        assert all(len(N[v])**2 <= len(V) and len(N[v] & Y) <= 2*d for v in V-Y)
    return 1 << len(pairs), splits, parity, layers


def closure():
    # 五点图以外的树例。三个度为四的分枝点使中心进入闭包。
    V = set(range(13))
    E = {(0, v) for v in (1, 2, 3)} | {(v, 3*v+j) for v in (1, 2, 3) for j in (1, 2, 3)}
    N = adjacent(V, E)
    assert len(E) == 12 and all(sum(w < v for w in N[v]) == 1 for v in V-{0})
    d = 1
    Y = {v for v in V if len(N[v])**2 > len(V)}
    assert Y == {1, 2, 3}
    added = {v for v in V-Y if len(N[v] & Y) > 2*d}
    assert added == {0} and len(added) <= len(Y)
    Y |= added
    assert all(len(N[v] & Y) <= 2*d for v in V-Y)
    return len(V), len(added)


def stars():
    # 用二项分布的概率质量函数直接求尾和，检验两种情形下使用的初等界。
    high = low = 0
    for n in (100, 200, 300, 600, 900):
        b = n//3
        for p in (Q(1, 200), Q(1, 50), Q(1, 8), Q(1, 5), Q(1, 3)):
            mu = b*p
            a = [comb(b, k)*p**k*(1-p)**(b-k) for k in range(b+1)]
            assert sum(a) == 1
            assert sum(k*k*pk for k, pk in enumerate(a)) == mu*mu+mu*(1-p)
            for ell in range(1, n//100+1):
                tail = sum(a[ell:])
                if mu >= 2*ell:
                    assert tail >= mu**2/(4*(mu**2+mu)) >= Q(1, 6)
                    high += 1
                else:
                    assert b-ell+1 >= Q(n, 4)
                    assert tail >= a[ell] > 0
                    low += 1
    return high, low


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请勿以 -O 或 -OO 运行此脚本")
    print("compression", compression())
    print("matching", matching())
    print("decomposition", graph_checks())
    print("closure", closure())
    print("stars", stars())

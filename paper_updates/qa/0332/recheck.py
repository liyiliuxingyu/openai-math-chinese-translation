"""第 332 篇的独立有限算例。这里只核对具体构型和指数，不推断极限论证或一般定理。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations


def side(a, b, p):
    return (b[0]-a[0])*(p[1]-a[1]) - (p[0]-a[0])*(b[1]-a[1])


def slope(a, b):
    return F(b[1]-a[1], b[0]-a[0])


def cross(e, f):
    a, b = e
    u, v = f
    return side(a, b, u)*side(a, b, v) < 0 and side(u, v, a)*side(u, v, b) < 0


def sweep(P, counts):
    # §1 和 §2，先检查一般构型，再从几何定义和扫描独立地求中间秩。
    n = len(P)
    assert n % 2 == 0 and len({x for x, y in P}) == n
    pairs = list(combinations(P, 2))
    s = sorted(slope(*pair) for pair in pairs)
    assert len(s) == len(set(s))
    crossings = set()
    for e, f in combinations(pairs, 2):
        if cross(e, f):
            a, b = e
            u, v = f
            m, h = slope(*e), slope(*f)
            x = F(u[1]-a[1]+m*a[0]-h*u[0], m-h)
            y = a[1]+m*(x-a[0])
            assert (x, y) not in crossings
            crossings.add((x, y))
    halves = {frozenset((a, b)) for a, b in pairs
              if sum(side(a, b, p) > 0 for p in P) == n//2-1}
    examples = [s[0]-1]+[(a+b)/2 for a, b in zip(s, s[1:])]+[s[-1]+1]
    orders = [sorted(P, key=lambda p: p[1]-t*p[0]) for t in examples]
    states = [[frozenset(row[:k]) for row in orders] for k in range(n+1)]
    counts["configurations"] += 1
    counts["halving pairs"] += len(halves)
    all_switches = 0
    for k, row in enumerate(states):
        changes = [a ^ b for a, b in zip(row, row[1:])]
        assert all(len(set_) in (0, 2) for set_ in changes)
        switches = [c for c in changes if c]
        all_switches += len(switches)
        assert len(switches) == len(set(switches))
        if 2*k == n:
            assert halves == set(switches)
        # 由对偶交点下方的直线数独立求每个秩的切换次数。
        assert len(switches) == sum(sum(side(a, b, p) < 0 for p in P) == k-1
                                    for a, b in pairs)
        counts["ranks"] += 1
        ends = {}
        for d in range(1, n+1):
            size = (d+1)//2
            i = 0
            ends[d] = set()
            edges = []
            for j in range(1, len(row)):
                if len(row[i]-row[j]) < size:
                    continue
                L, G = row[i]-row[j], row[j]-row[i]
                assert len(L) == len(G) == size
                for x in L:
                    for y in G:
                        assert x[0] < y[0] and examples[i] < slope(x, y) < examples[j]
                        edges.append((x, y))
                i = j
                ends[d].add(j)
            assert len(edges) == len(set(edges)) == size**2*len(ends[d])
            S = len({p for e in edges for p in e})
            assert sum(cross(e, f) for e, f in combinations(edges, 2)) <= 2*size**2*S**2
            counts["distance thresholds"] += 1
        for i, start in enumerate(row):
            active = set()
            for j in range(i+1, len(row)):
                active.update(changes[j-1])
                counts["intervals"] += 1
                a = len(active)
                d = len(start-row[j])
                assert bool(d) == bool(active)
                for b in range(1, a+1):
                    counts["activity thresholds"] += 1
                    if b < 4:
                        assert d >= 1
                    else:
                        c = b//4
                        rank = k+c if 2*len(active-start) >= b else k-c
                        assert 0 <= rank <= n
                        assert len(states[rank][i]-states[rank][j]) >= c
                for threshold in range(1, d+1):
                    assert any(i < z <= j for z in ends[threshold])
                # §8 中的局部秩与限制等式，同时计入端点状态。
                if a:
                    r = k-len(start-active)
                    for t in range(i, j+1):
                        picked = [p for p in orders[t] if p in active][:r]
                        assert frozenset(picked) == row[t] & active
    assert all_switches == len(pairs)


def strips():
    # §7，开圆盘中的近点与远点。用单位圆的有理参数保证不受角度舍入影响。
    B = {(-2, 0), (-1, 1), (0, 0), (1, 0), (2, 1)}
    P = B | {(-9, 3500), (-7, 2200), (8, 2600), (10, -4000)}
    assert B == {p for p in P if p[0]**2+p[1]**2 < 16}
    normals = {q: (F(1000000-q*q, 1000000+q*q), F(2000*q, 1000000+q*q))
               for q in (0, -3, -2, 1, 3)}
    theta = F(6, 1000)
    rho = 4*theta
    projections = {}
    for q, (a, b) in normals.items():
        assert a*a+b*b == 1 and (a-1)**2+b*b <= theta**2
        projections[q] = sorted((a*x+b*y, (x, y)) for x, y in P)
        assert len({v for v, p in projections[q]}) == len(P)
    tested = losses = gains = both = 0
    for k in range(1, len(P)):
        for seq in permutations((-3, -2, 1, 3)):
            for weight in (F(1, 100), F(1, 2), F(99, 100)):
                rows, cuts = [], []
                for q in (0,)+seq:
                    order = projections[q]
                    c = (1-weight)*order[k-1][0]+weight*order[k][0]
                    cuts.append(c)
                    rows.append({p for v, p in order if v < c})
                    assert len(rows[-1]) == k and all(v != c for v, p in order)
                A = set().union(*(x ^ y for x, y in zip(rows, rows[1:])))
                covering = [{p for p in B if abs(p[0]-t) <= 3*rho}
                            for t in (cuts[0], min(cuts), max(cuts))]
                outer = (A & B) - set().union(*covering)
                l, g = outer & rows[0], outer-rows[0]
                minus, plus = cuts.index(min(cuts)), cuts.index(max(cuts))
                for rev in (False, True):
                    exits = entries = 0
                    history = [(0, 0)]
                    for x, y in zip(rows, rows[1:]):
                        for u, v in zip(sorted(x-y), sorted(y-x, reverse=rev)):
                            exits += u in B and v not in B
                            entries += v in B and u not in B
                        assert len(rows[0] & B)-len(y & B) == exits-entries
                        history.append((exits, entries))
                    if l:
                        assert l <= rows[0]-rows[minus] and not (rows[minus]-rows[0]) & B
                        assert len(l) <= history[minus][0]
                    if g:
                        assert g <= rows[plus]-rows[0] and not (rows[0]-rows[plus]) & B
                        assert len(g) <= history[plus][1]
                    C = exits+entries
                    assert len(outer) <= 2*C
                    assert len(A & B) <= 2*C+sum(map(len, covering))
                    tested += 1
                    losses += bool(l)
                    gains += bool(g)
                    both += bool(l and g)
    assert losses and gains and both
    return tested, losses, gains, both


def exponents():
    eta = F(1, 16)
    d = 2/(1+eta)
    assert d == F(32, 17) > F(7, 4)
    assert (d-1)/3-F(1, 4) == F(3, 68)
    assert F(3, 4)-F(2, 3) == F(1, 12)
    for t in range(2, 21):
        # q = 2^t 时，最终归纳因子按以 2 为底的对数计算。
        beta = F(4, 3)-F(1, 2*t)
        assert t*(F(4, 3)-beta)-1 == F(-1, 2)
        q = 2**t
        for n in (4*q, 4*q+1, 5*q-1, 9*q+2):
            b = n//q-1
            assert F(n, 2*q) <= b < F(n, q) and b+1 <= F(n, q)


if __name__ == "__main__":
    counts = Counter()
    for n in (4, 6, 8, 10, 12):
        for mode in (0, 1):
            points = [(i, (i**4+71*i**3+47*i**2+13*i) % 1000003
                       if not mode else ((71*i+17)**5 % 200003))
                      for i in range(n)]
            sweep(points, counts)
    print(dict(counts))
    print("three strips: matchings, loss, gain, both", strips())
    exponents()
    print("exponents OK")

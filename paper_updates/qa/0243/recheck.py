"""第 243 篇的有限实例复算。只用有理数，不用浮点近似。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import ceil, inf
from pathlib import Path

BASE = Path(__file__).resolve().parents[2]


def check_text():
    for folder in ("original/0243/build", "translated/0243"):
        for name, parts in {
            "preliminaries": [r"C=\lceil20n^2/\varepsilon_0\rceil+1",
                              r"d_M(x,y)=\min\{C,\max\{1,\lceild(x,y)/u\rceil\}\}"],
            "sampling": [r"r^0(w)=\min_{1\lej\len}\max\{d_j,P/(mj)\}>0"],
            "completion": [r"C(V)+D(t-1,U\setminusV)", r"\Psi(X)=K+\sum_{p\inD}",
                           "1.922065432P<1.94P", r"\frac3{197}"],
            "local": [r"10+60000\cdot2^{3999}"],
            "strictness": [r"\rho=\frac{1}{200B}", r"c(T)=\frac{\rho^2}{100}"],
            "assembly": [r"\xi=\varepsilon_0=\gamma/16", r"\sigma=\gamma/4",
                         r"2-\frac34\gamma-\frac{15}{128}\gamma^2"],
        }.items():
            raw = (BASE / folder / "sections" / (name + ".tex")).read_text("utf-8")
            for key in parts:
                assert key in "".join(raw.split()), (folder, name, key)
    kappa, theta = F(1, 10**6), F(38, 100)
    a = 1 + theta * (2 + kappa) * F("1.2")
    assert a == F("1.912000456")
    assert a + F(".01") + (63 + theta * F("5.2")) * kappa == F("1.922065432")
    assert 1 - F("1.94") / F("1.97") == F(3, 197)
    t = 200 * (10 + 60000 * 2**3999)
    c = F(1, 200 * (t + 2)) ** 2 / 100
    g = min(F(3, 100), c / 100)
    assert 0 < g < 1
    assert (2-g) * (1+g/16)**2 == 2-3*g/4-15*g**2/128-g**3/256 <= 2-g/2
    assert (2-g/2) + 6*g/24 == 2-g/4


def rounding(counts):
    # Four indexed clients, with coincidences, long gaps and an active cap.
    sites = (0, 2, 6, 5000)
    n = 4
    for clients in combinations_with_replacement((0, 1, 3, 10, 5000), n):
        points = clients + sites
        for k in range(1, 4):
            candidates = [s for l in range(1, k+1) for s in combinations(range(n, len(points)), l)]
            costs = {s: [min(abs(x-points[y]) for y in s) for x in clients] for s in candidates}
            best = min(candidates, key=lambda s: sum(costs[s]))
            p, largest = sum(costs[best]), max(costs[best])
            if p == 0:
                assert set(clients) <= set(sites) and len(set(clients)) <= k
                counts["zero"] += 1
                continue
            for eps in (F(1, 2), F(1, 5)):
                u, cap = eps*largest/n, ceil(20*n*n/eps)+1
                d = [[0 if i == j else min(cap, max(1, ceil(abs(x-y)/u)))
                      for j, y in enumerate(points)] for i, x in enumerate(points)]
                assert all(d[i][j] <= d[i][l]+d[l][j] for i, j, l in product(range(len(d)), repeat=3))
                counts["capped"] += int(any(cap in row for row in d))
                table = {s: sum(min(row[y] for y in s) for row in d[:n]) for s in candidates}
                q = min(table.values())
                assert q <= p/u+n <= n*n/eps+n and 5*q < cap
                for s, value in table.items():
                    if value <= 5*q:
                        assert sum(costs[s]) <= u*value <= F(value, q)*(1+eps)*p
                        counts["transfer"] += 1
                counts["rounded"] += 1


def radii(counts):
    for tail in combinations_with_replacement(range(1, 9), 4):
        ds = (0,) + tail
        for p, m in product(range(1, 22), range(1, 6)):
            q = min(max(d, F(p, m*j)) for j, d in enumerate(ds, 1))
            # For an integer distance, the left population changes only at an integer.
            assert q * sum(d <= q for d in ds) >= F(p, m)
            assert q * sum(d < q for d in ds) <= F(p, m)
            counts["radius"] += 1


def blue(counts):
    # Compare the subset recurrence with direct enumeration of destination sets.
    sites = (0, 2, 4, 6, 8, 10)
    for b in range(1, 5):
        for shift in range(4):
            for missing in (False, True):
                pool = [(s, (j+shift) % 4) for j, s in enumerate(sites)]
                offers = [[(s, w) for j, (s, w) in enumerate(pool) if (j+shift) % b == i]
                          for i in range(b)]
                if missing:
                    offers[-1] = []
                def one(i, dest):
                    return min((w * min(abs(x-s) for x in dest) for s, w in offers[i]), default=inf)
                labels = frozenset(range(b))
                dp = {(0, frozenset()): 0}
                for t in range(1, b+1):
                    for l in range(1, b+1):
                        for us in combinations(range(b), l):
                            u = frozenset(us)
                            values = []
                            for size in range(1, l+1):
                                for v in combinations(us, size):
                                    block = min(sum(one(i, [x]) for i in v) for x in sites)
                                    values.append(block + dp.get((t-1, u.difference(v)), inf))
                            dp[t, u] = min(values)
                    fast = min(dp[h, labels] for h in range(1, t+1))
                    direct = min(sum(one(i, dest) for i in range(b))
                                 for l in range(1, t+1) for dest in combinations(sites, l))
                    assert fast == direct and (direct == inf) == missing
                    counts["blue"] += 1


def surrogate(counts):
    # a=2, c=1, m=3. Keep separate copies where the facility balls intersect.
    clients, sites = tuple(range(1, 16, 2)), set(range(0, 14, 2))
    anchor = {0, 2, 6, 8, 12}
    def branches(live, r):
        for b in (1, 2):
            for blue_points in combinations(sorted(live), b):
                rest = live.difference(blue_points)
                for green in [set()] + [{s} for s in sorted(rest)]:
                    red = rest-green
                    if r-b <= len(red):
                        yield blue_points, green, red, r-b

    for deleted in (set(), {2}):
        live = anchor - deleted
        for centers in ((3, 7), (5, 9), (1, 5)):
            leaves = [(w, 3) for w in centers]
            balls = [[s for s in sorted(sites) if abs(s-w) <= r] for w, r in leaves]
            copies = [(i, x) for i, ball in enumerate(balls) for x in ball]
            def dummy(x):
                return min([15]+[abs(x-w)+r for w, r in leaves])
            def dist(x, points):
                return min((abs(x-y) for y in points), default=inf)
            h = {x: min(dist(x, live), dummy(x)) for x in clients}
            assigned = Counter(min(live, key=lambda y: (abs(x-y), y))
                               for x in clients if dist(x, live) <= dummy(x))
            for blue_points, green, red, needed in branches(live, 3-len(deleted)):
                # Each selected blue point has a unique label, with one shared destination.
                k, dest = min((sum(assigned[s]*abs(s-x) for s in blue_points), x) for x in sites)
                counts["positive K"] += int(k > 0)
                counts["green"] += int(bool(green))
                costs = {}
                for mask in range(1 << len(copies)):
                    chosen = [(i, x) for j, (i, x) in enumerate(copies) if mask >> j & 1]
                    underlying = {x for i, x in chosen}
                    red_costs = sorted((assigned[s] * min(dummy(s), dist(s, green | underlying)), s) for s in red)
                    value = sum(min(h[x], dist(x, underlying)) for x in clients)
                    costs[mask] = k + value + sum(t for t, s in red_costs[:needed])
                    if len({i for i, x in chosen}) != len(chosen):
                        continue
                    fill = {dict(chosen).get(i, ball[0]) for i, ball in enumerate(balls)}
                    keep = red - {s for t, s in red_costs[:needed]}
                    output = green | keep | fill | {dest}
                    assert 0 < len(output) <= len(anchor)
                    assert sum(dist(x, output) for x in clients) <= costs[mask]
                    counts["realized"] += 1
                    counts["repeated"] += int(len(chosen) > len(underlying))
                for mask in costs:
                    off = [1 << j for j in range(len(copies)) if not mask >> j & 1]
                    for a in off:
                        assert costs[mask] >= costs[mask | a]
                        counts["monotone"] += 1
                    for a, b in combinations(off, 2):
                        assert costs[mask]+costs[mask | a | b] >= costs[mask | a]+costs[mask | b]
                        counts["submodular"] += 1


if __name__ == "__main__":
    check_text()
    counts = Counter()
    for test in (rounding, radii, blue, surrogate):
        test(counts)
    assert counts["repeated"] and counts["capped"] and counts["positive K"] and counts["green"]
    print(dict(counts))

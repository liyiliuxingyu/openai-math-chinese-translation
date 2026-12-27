"""Paper 309. Exact finite examples for selected identities, not asymptotic proofs."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path


def distance_fibers():
    """The two edge sampling laws, (3.1), and the product used before (6.10)."""
    pairs = triples = 0
    for width, height in ((3, 3), (4, 3), (5, 4)):
        points = list(product(range(width), range(height)))
        fibers = defaultdict(list)
        for x, y in permutations(points, 2):
            a, b = y[0]-x[0], y[1]-x[1]
            t = a*a + b*b
            # (a+ib)(a-ib); these tests use only small integers.
            assert (a*a - b*(-b), a*(-b) + b*a) == (t, 0)
            fibers[x, t].append(y)
            pairs += 1
        selected = {k: ys for k, ys in fibers.items() if len(ys) >= 2}
        incoming = defaultdict(set)
        total = sum(map(len, selected.values()))
        by_fiber = {}
        for (x, t), ys in selected.items():
            for y in ys:
                by_fiber[x, y] = Q(len(ys), total) / len(ys)
                incoming[y].add(x)
            for y, z in permutations(ys, 2):
                # Real and imaginary parts of
                # (conj(z)-conj(y))*(z-x)*(y-x) = t*(y-z).
                a, b = z[0]-x[0], z[1]-x[1]
                c, d = y[0]-x[0], y[1]-x[1]
                u, v = a*c-b*d, a*d+b*c
                assert ((a-c)*u+(b-d)*v, (a-c)*v-(b-d)*u) == (t*(c-a), t*(d-b))
                triples += 1
        by_target = {(x, y): Q(len(xs), total)/len(xs)
                     for y, xs in incoming.items() for x in xs}
        assert by_fiber == by_target and sum(by_target.values()) == 1
        assert set(by_target.values()) == {Q(1, total)}
    return pairs, triples


def subsets(p):
    for i in range(len(p)+1):
        for a in combinations(p, i):
            yield frozenset(a)


def off_diagonal():
    """(4.3), (5.3) for an additive kernel, and (5.4) by direct enumeration."""
    count = 0
    for n in range(2, 8):
        pairs = list(permutations(range(n), 2))
        all_sets = list(subsets(range(n)))
        cells = [(c, [(x, y) for x, y in pairs if x in c and y in c]) for c in all_sets]
        for bset in all_sets:
            k = len(bset)
            if k < 2:
                continue
            # Common denominator n(n-1)k(k-1).
            den = n*(n-1)*k*(k-1)
            pb, rb, pi = {}, {}, {}
            for x, y in pairs:
                pb[x, y] = n*(n-1) if x in bset and y in bset else 0
                rb[x, y] = 0 if x not in bset else (n-1)*(k if y in bset else k-1)
                pi[x, y] = k*(k-1)
            assert sum(pb.values()) == sum(rb.values()) == sum(pi.values()) == den
            for x in range(n):
                assert sum(rb[x, y] for y in range(n) if x != y) == (den//k if x in bset else 0)
                assert sum(rb[y, x] for y in range(n) if x != y) == den//n
            signed = {xy: pb[xy]-2*rb[xy]+pi[xy] for xy in pairs}
            assert sum(signed[xy]*(7+sum(t*t for t in xy)) for xy in pairs) == 0
            for c, inside in cells:
                m, b = len(c), len(c & bset)
                a, p = Q(m, n), Q(b, k)
                f, r, h = (Q(sum(dist[xy] for xy in inside), den) for dist in (pb, rb, pi))
                assert f == p*p - p*(1-p)/(k-1)
                assert r == a*p-Q(k, n)*p*(1-p)/(k-1)
                assert h == a*a - a*(1-a)/(n-1)
                assert f-2*r+h == (p-a)**2 + (Q(2*k, n)-1)*p*(1-p)/(k-1) - a*(1-a)/(n-1)
                if m <= 1:
                    assert f == r == h == 0
                else:
                    assert a*a/2 <= h <= a*a
                if b >= 2:
                    assert f >= p*p/2
                count += 1
    return count


def giant_example():
    """Figure 1. A genuine duplicate, with both copies retained."""
    root = Path(__file__).resolve().parents[2]
    for part in ("original/0309/build", "translated/0309"):
        text = (root/part/"figures/giant.tex").read_text(encoding="utf-8")
        assert text.count(r"$\{1,2,3,4,5\}$") == 1
        assert text.count(r"$\{6,7,8\}$") == 3
        assert text.count(r"$P\setminus G$") == 1
    p = set(range(1, 9))
    g, c = set(range(1, 6)), {6, 7, 8}
    assert p-g == c
    for x, y in permutations(p, 2):
        old = sum(x in b and y in b for b in (g, c))
        new = sum(x in b and y in b for b in (p-g, c))
        assert old-1 == new-(x not in g)-(y not in g)
    return 8*7


def weight(p):
    # Symmetric piecewise linear cutoff, delta = 1/5.
    return max(0, min(1, 10*min(p, 1-p)-1))


def tail(values, w=weight):
    """Integrate w(Pr(X>=u)) exactly between consecutive distinct atoms."""
    atoms = sorted(set(values))
    return sum((hi-lo)*w(Q(sum(x >= hi for x in values), len(values)))
               for lo, hi in zip(atoms, atoms[1:]))


def hierarchy():
    """(3.5), (6.8), (6.9), (6.12), and the lower bound in Lemma 6.1."""
    points = frozenset(range(12))
    def partition(*ends):
        return [frozenset(range(x, y)) for x, y in zip((0, *ends), (*ends, 12))]
    # The other levels are the whole space at r <= -3 and singletons at r > 5.
    layers = [(-3, -1, partition(7)), (-1, 2, partition(2, 7, 9)),
              (2, 5, partition(2, 5, 7, 9, 11))]
    degree = {(x, y): -3 for x, y in permutations(points, 2)}
    outside, overlap = Counter(), Counter()
    cuts = []
    last_giant = -3
    for start, end, cells in layers:
        g = next((c for c in cells if 2*len(c) > len(points)), None)
        if g is not None:
            last_giant = end
            for x in points-g:
                outside[x] += end-start
        for b in cells:
            for x, y in permutations(b, 2):
                degree[x, y] = end
            c = points-b if b == g else b
            for x, y in permutations(c, 2):
                overlap[x, y] += end-start
            cuts.append((b, end-start))
    for x, y in degree:
        assert degree[x, y] == last_giant+overlap[x, y]-outside[x]-outside[y]
    # Symbolic infinities can be truncated outside the finite range because
    # the cutoff vanishes on sets of at most one sampled leaf and their complements.
    projections = 0
    for sample in (points, points-{1}, points-{2, 10}):
        lengths = [(b, width*weight(Q(len(b & sample), len(sample)))) for b, width in cuts]
        def cut(x, y):
            return sum(length for b, length in lengths if (x in b) != (y in b))
        for x in points:
            assert cut(None, x) == tail([degree.get((x, z), 20) for z in sample])
            projections += 1
            for y in points-{x}:
                assert cut(x, y) == tail([degree.get((y, z), 20)-degree.get((x, z), 20)
                                         for z in sample])
                projections += 1
        if sample == points:
            graph = {(x, y): cut(x, y) for x, y in product(points, repeat=2)}
            edges = lengths
    total = sum(length for _, length in edges)
    assert total > 0
    assert all(10*min(len(b), 12-len(b)) >= 12 for b, length in edges if length)
    diff = sum(abs(graph[x, y]-graph[z, y]) for x, z, y in product(points, repeat=3))
    assert diff / 12**3 >= Q(1, 25*32*81)*total
    dest = (0, 1, 6, 10)
    matchings = list(permutations(dest))
    plans = 0
    for src in combinations_with_replacement(sorted(points), 4):
        direct = min(sum(graph[x, y] for x, y in zip(src, order)) for order in matchings)
        balance = sum(length * abs(sum(x in b for x in src)-sum(y in b for y in dest))
                      for b, length in edges)
        assert direct == balance
        plans += 1
    return len(degree), projections, plans, 12**3


def mobius():
    """(7.6) and (7.8) on finite laws, measuring logarithmic distances in base two."""
    count = 0
    for a, b, sign, h in product((-3, 2), (3, 5), (-1, 1), range(-3, 4)):
        u, v = a+2, b+sign*Q(2)**h
        t = (u-a)*(v-b)
        assert t != 0 and -a*b-(t-a*b) == -t
        before, after = [], []
        for j in range(-3, 4):
            r = Q(2)**j
            z = a+(u-a)*r/(1+r)
            image = b+t/(z-a)
            assert abs((z-a)/(z-u)) == r and abs(image-v) == Q(2)**(h-j)
            before.append(j)
            after.append(j-h)
        for ell in range(3, 9):
            def w(p):
                return max(0, min(1, 2*ell*min(p, 1-p)-1))
            assert tail(before, w) == tail(after, w) > 0
            count += 1
    return count


if __name__ == "__main__":
    print("ordered pairs and fiber triples", distance_fibers())
    print("subset pairs", off_diagonal())
    print("giant replacement", giant_example())
    print("depth identities, projections, transport tests, tree triples", hierarchy())
    print("Mobius tail integrals", mobius())


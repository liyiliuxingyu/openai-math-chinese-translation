"""Small exact checks for 0294. These do not prove the infinite tiling claims."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path


def words(p):
    n = p**2
    height = 2*n
    assert p > 200 and all(p % t for t in range(2, 15))
    assert (n-3)*(height-3) > 16*p*(3*height+2*n)
    assert (p**4-7) % 6 == 0

    def f(x):
        if not x:
            return 1
        while x % p == 0:
            x //= p
        return x % p

    cases = [(0, 0), (p, 1), (-p, 2), (0, -2*p**3),
             (p**2, -p**3), (-1, p+1), (-p**2, -2*p**2)]
    counts = Counter()
    for d, e in cases:
        a, b = (d, e) if d or e else (0, 1)
        while a % p == b % p == 0:
            a, b = a//p, b//p
        for i in range(n):
            y = f(d*i + e)
            x = a*i + b
            assert 1 <= y < p and y == f(x)
            if x % p:
                assert y == x % p
                counts[0] += 1
            elif x % n:
                assert y == (x//p) % p
                counts[1] += 1
            else:
                counts[2] += 1
    assert set(counts) == {0, 1, 2}
    return sum(counts.values())


def cycles():
    # One binary digit per channel. Test all g, d, k and all inputs e.
    maps = list(product(range(2), repeat=2))
    total = 0
    for width in (1, 2, 3):
        vectors = list(product(range(2), repeat=width))
        for g in product(maps, repeat=width):
            always = True
            for d in product(maps, repeat=width):
                for k in vectors:
                    images = {tuple((e[i]+g[i][(k[i]-d[i][e[i-1]]) % 2]) % 2
                                    for i in range(width)) for e in vectors}
                    if len(images) != len(vectors):
                        always = False
                    total += 1
            assert always == any(h[0] == h[1] for h in g)
    return total


def shifts(a, b):
    first, second, rows = Counter(), Counter(), []
    for u, v in product(range(a), range(b)):
        copies = 1 + (int(u == 0)-int(u == 1))*(int(v == 0)-int(v == 1))
        for _ in range(copies):
            rows.append((u, v, (first[v]-u) % a, (second[u]-v) % b))
            first[v] += 1
            second[u] += 1
    assert first == {v: a for v in range(b)} and second == {u: b for u in range(a)}
    assert len(rows) == a*b and len({(u, v) for u, v, _, _ in rows}) == a*b-2
    assert len({((u+ra) % a, v) for u, v, ra, _ in rows}) == a*b
    assert len({(u, (v+rb) % b) for u, v, _, rb in rows}) == a*b
    return rows


def test_blocks():
    # A synthetic 13-label model for the local bijections only. The paper uses p^4 labels.
    # Each tuple gives a copy index and the two inactive labels, with None for activity.
    labels = [(0, None, j) for j in range(3)]
    labels += [(c, i, None) for c, i in product(range(2), range(2))]
    labels += [(0, i, j) for i, j in product(range(2), range(3))]
    index = {s: j for j, s in enumerate(labels)}
    assert len(index) == 13
    total = 0
    for i, (a, b, r, sizes) in enumerate(((2, 17, 19, [2, 17]), (3, 23, 29, [3, 3, 23]))):
        blocks = [(sum(sizes[:j]), t, y) for j, t in enumerate(sizes) for y in range(t)]
        assert len(blocks) == r
        rows = shifts(a, b)
        for x, k in ((-37, r-1), (0, 0), (43, 1)):
            ordinary, seed = set(), set()
            for l, (u, v, ra, rb) in product(range(r), rows):
                low = (k-l) % r
                offset, size, y = blocks[low]
                rho = ra if size == a else rb
                beta = offset+(y+x-rho) % size
                c = ((u+y) % a, v) if size == a else (u, (v+y) % b)
                ordinary.add((c, beta))
                for copy, y1, y2 in labels:
                    src = [y1, y2]
                    # h1 mod a of the other seed is zero.
                    out = [None if t is None else (t+x-(ra if j == i else 0)) % (2+j)
                           for j, t in enumerate(src)]
                    z = index[(copy, *out)]
                    if src[i] is None:
                        seed.add((c, beta, z))
                    else:
                        seed.add((((u+src[i]) % a, v), low, z))
            assert len(ordinary) == a*b*r
            assert len(seed) == a*b*r*len(labels)
            total += len(ordinary) + len(seed)
    return total


def stack():
    colors = [{0, 1, 3}, {2, 4, 5, 6}]
    assert all({(x-y) % 7 for x in s for y in s} == set(range(7)) for s in colors)
    pieces = [{0, 1}, {2, 5}]
    a = {0, 2, 4}
    for f in pieces:
        assert Counter((x+y) % 6 for x in a for y in f) == {x: 1 for x in range(6)}
    tile = [(x, y) for f, s in zip(pieces, colors) for x, y in product(f, s)]
    coverage = Counter(((t+x) % 6, y) for t in a for x, y in tile)
    assert coverage == {p: 1 for p in product(range(6), range(7))}
    return len(coverage)


def geometry():
    m = 32
    multiplicity = Counter(i-j for i, j in product(range(-2, 3), repeat=2))
    assert min(prod(multiplicity[t] for t in v)
               for v in product(range(-2, 3), repeat=3)) == 27
    k = m**3//3-1
    assert (2*m+1)**3 * (15625-27)**k < 15625**k
    # Exact grid of third-integers in the closed box with m=2.
    n = 2
    grid = range(-3*n, 3*n+1)
    cases = 0
    for v in product(grid, repeat=3):
        if all(t % (3*n) == 0 for t in v):
            continue
        d = [t//3 for t in v]
        if all(t % n == 0 for t in d):
            j = next(j for j in range(3) if v[j] % 3)
            d[j] += 1
        assert any(t % n for t in d)
        assert all(abs(r) <= n and abs(3*r-t) < 3 for r, t in zip(d, v))
        cases += 1
    return cases


def read_source():
    base = Path(__file__).resolve().parents[2]
    for stem in ('original/0294/build', 'translated/0294'):
        root = base / stem / 'sections'
        word = (root/'02-word-rule.tex').read_text(encoding='utf-8')
        model = (root/'05-common-solution.tex').read_text(encoding='utf-8')
        geo = (root/'07-three-dimensions.tex').read_text(encoding='utf-8')
        assert 'N-3-48p' in word and '16p(3K+2N)' in word
        assert '(D-7)/6' in model and r'\Zmod2\times\Zmod3' in model
        assert r'k_m=\lfloor m^3/3\rfloor-1' in geo and '(3/25)^3=27/15625' in geo


if __name__ == '__main__':
    read_source()
    print('0294 exact sample counts', dict(word_entries=words(211), cycle_maps=cycles(),
          block_images=test_blocks(), stack_points=stack(), closed_box_points=geometry()))

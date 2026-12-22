"""Finite checks only for 0295. The degree and cohomology arguments are not verified here."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path


def source():
    root = Path(__file__).resolve().parents[2]
    for stem in ("original/0295/build", "translated/0295"):
        sections = root / stem / "sections"
        geometry = (sections / "geometry.tex").read_text(encoding="utf-8")
        links = (sections / "six-labels.tex").read_text(encoding="utf-8")
        blocks = (sections / "ten-labels.tex").read_text(encoding="utf-8")
        last = (sections / "conclusion.tex").read_text(encoding="utf-8")
        assert r"2-2\langle u,v\rangle^2" in geometry
        assert all(t in geometry for t in (r"\sqrt6", r"\sqrt{12}", "3a_{44}"))
        assert r"2\cdot15/3=10" in links
        assert r"B_y=p^{-1}(y)\cup\{y\}" in blocks and "|R|=6-t" in blocks
        assert r"\|y\|_F^2=3/4" in last and r"\|v_i\|^2=5/4" in last


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def geometry():
    # One representative for each rational line through the punctured ternary grid.
    reps = [u for u in product(range(-1, 2), repeat=4) if next((x for x in u if x), 0) == 1]
    assert len(reps) == 40
    table = {}
    for u in reps:
        p = [Q(x*y, dot(u, u)) for x in u for y in u]
        assert sum(p[::5]) == 1
        assert all(dot(p[4*i:4*i+4], p[4*j:4*j+4]) == p[4*i+j]
                   for i, j in product(range(4), repeat=2))
        table[u] = p
        y = [v - Q(i % 5 == 0, 4) for i, v in enumerate(p)]
        assert dot(y, y) == Q(3, 4)
    diameters = 0
    for u, v in product(reps, repeat=2):
        z = [a-b for a, b in zip(table[u], table[v])]
        a, b, c, d = z[::5]
        distance = dot(z, z)
        iso = ((a-b)**2 / 2 + (a+b-2*c)**2 / 6 + (a+b+c-3*d)**2 / 12
               + 2*sum(z[i]**2 for i in (1, 2, 3, 6, 7, 11)))
        assert distance == iso == 2-2*Q(dot(u, v)**2, dot(u, u)*dot(v, v))
        assert (distance == 2) == (dot(u, v) == 0)
        diameters += distance == 2
    assert 0 < diameters < len(reps)**2
    return len(reps)**2, diameters


def triples(u):
    return tuple(map(frozenset, combinations(sorted(u), 3)))


def triangle_systems():
    c = frozenset(range(4, 10))
    pairs = [(t, c-t) for t in triples(c) if 4 in t]
    assert len(pairs) == 10
    systems = []
    for choice in product(*pairs):
        count = Counter(e for t in choice for e in combinations(sorted(t), 2))
        if count == {e: 2 for e in combinations(sorted(c), 2)}:
            systems.append(frozenset(choice))
    assert len(systems) == 12
    for system in systems:
        link = {a: {t-{a} for t in system if a in t} for a in c}
        for a in c:
            # A connected simple 2-regular graph on five vertices is a five-cycle.
            assert all(sum(b in e for e in link[a]) == 2 for b in c-{a})
            reached = {min(c-{a})}
            for _ in range(4):
                reached = reached.union(*(e for e in link[a] if e & reached))
            assert reached == c-{a}
        for u in combinations(c, 4):
            assert 0 < len(system.intersection(triples(u))) < 4
        for a, b in combinations(c, 2):
            for r in combinations(c-{a, b}, 3):
                assert {e for e in link[a] if e.issubset(r)} != {e for e in link[b] if e.issubset(r)}
        for a in c:
            keep = {t for t in system if a not in t}
            assert system == keep.union(c-t for t in triples(c-{a}) if t not in keep)
    return systems


def blocks(systems):
    # Fix S, and test all maps from S to its six-label complement.
    s = frozenset(range(4))
    labels = frozenset(range(10))
    c = labels - s

    def partition(p):
        return {frozenset([y]+[v for v in p if p[v] == y]) for y in p.values()}

    rejected = Counter()
    forced = 0
    for values in product(c, repeat=4):
        p = dict(enumerate(values))
        groups = partition(p)
        for v in s:
            a = p[v]
            alt = {w: v if p[w] == a else p[w] for w in s-{v}}
            alt[a] = v
            assert partition(alt) == groups
        outside = c-set(values)
        assert len(outside) == 6-len(groups)
        if len(groups) == 4:
            assert all(len(b & s) == 1 for b in groups)
            rejected["no_pair"] += 1
            continue
        if len(outside) >= 4:
            # Checked above: any four labels in the complement contain a triangle.
            assert all(system.intersection(triples(outside)) for system in systems)
            rejected["outside"] += 1
            continue
        assert sorted(map(len, groups)) == [2, 2, 3] and len(outside) == 3
        rejected["extensions"] += 1
        for system in systems:
            if outside in system:
                continue
            for pair in combinations(outside, 2):
                candidates = [t for t in system if t.issuperset(pair)]
                assert len(candidates) == 2
                extensions = [sum(any(len(b.intersection(t | {u})) >= 2 for b in groups)
                                  for u in labels-t) for t in candidates]
                assert min(extensions) == 1
                forced += 1
    assert sum(rejected.values()) == 6**4 and rejected['extensions'] == 720
    return dict(rejected), forced


def gram():
    # The matrix I + J/4 is the Gram matrix of e_i + e_(s+1)/2 in an auxiliary space.
    count = 0
    for s in range(1, 17):
        vectors = [[int(i == j) for j in range(s)] + [Q(1, 2)] for i in range(s)]
        for i, v in enumerate(vectors):
            assert dot(v, v) == Q(5, 4) and dot(v, v) + Q(3, 4) == 2
            for j, w in enumerate(vectors):
                assert dot(v, w) == (i == j) + Q(1, 4)
                z = [x-y for x, y in zip(v, w)]
                assert dot(z, z) == 2*(i != j)
                count += 1
    return count


if __name__ == "__main__":
    source()
    systems = triangle_systems()
    print('0295 ordered pairs at all / maximal distances', geometry())
    print('six-label systems', len(systems))
    print('block cases and forced extensions', blocks(systems))
    print('Gram entries', gram())

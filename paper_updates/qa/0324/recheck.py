"""第 324 篇。仅检验局部群、相对链和权重公式的小例，不推断全局消失性。"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def patterns():
    # N=3，q=3。逐个枚举有向三角形的真边子集。分别在多项式环和两个商环中乘生成元。
    identity = tuple(int(i == j) for i in range(3) for j in range(3))
    # 每项用 (常数项, 一次项) 记录，单独检查乘法没有产生高次项。
    identity = tuple((x, 0) for x in identity)

    def step(g, j, m):
        a, b = (j-1) % 3, j
        h = list(g)
        for i in range(3):
            x, y = g[3*i+a]
            u, v = g[3*i+b]
            if j == 0:
                if m != 2:
                    assert y == 0
                x, y = 0, x
            h[3*i+b] = (u+x) % 3, (v+y) % 3
        return tuple(h)

    def closure(J, m):
        seen = {identity}
        queue = [identity]
        while queue:
            g = queue.pop()
            for j in J:
                h = step(g, j, m)
                if h not in seen:
                    seen.add(h)
                    queue.append(h)
        return seen

    def description(J):
        choices = []
        for a, b in product(range(3), repeat=2):
            if a == b:
                choices.append([(1, 0)])
                continue
            path = {(a+s+1) % 3 for s in range((b-a) % 3)}
            if not path <= J:
                choices.append([(0, 0)])
            else:
                choices.append([(0, i) if 0 in path else (i, 0) for i in range(3)])
        return set(product(*choices))

    groups = {}
    for mask in range(7):
        J = frozenset(j for j in range(3) if (mask >> j) & 1)
        g = description(J)
        for m in (None, 2, 3):
            assert closure(J, m) == g
        assert len(g) == (1, 3, 27)[len(J)]
        groups[J] = g
    for j, k in product(groups, repeat=2):
        assert groups[j] & groups[k] == groups[j & k]
    return len(groups), len(groups)**2


def faces(facets):
    return {frozenset(s) for f in facets for r in range(len(f)+1) for s in combinations(f, r)}


def boundary(s):
    return {s - {v} for v in s}


def attachments():
    # 增广链包括空面。O 分别取仅有空面的复形、两个离散点和三角形的边界。
    count = 0
    for d in (1, 2, 3):
        F = frozenset(range(d))
        for O in (faces([()]), faces([(4,), (5,)]), faces([(4, 5), (4, 6), (5, 6)])):
            block = {a | b for a in faces([F]) for b in O}
            old = {a | b for a in faces(boundary(F)) for b in O}
            assert block - old == {F | b for b in O}
            for s in block - old:
                assert len(s)-1-d == len(s-F)-1
                assert boundary(s)-old == {F | b for b in boundary(s-F)}
                count += 1
    return count


def weights():
    # 三个四面体的二维骨架，三角形重数不全相同。直接形成两套权重。
    chambers = [frozenset(x) for x in ((0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4))]
    layers = [sorted((f for f in faces(chambers) if len(f) == r), key=sorted) for r in (1, 2, 3)]
    triangles = layers[2]
    multiplicity = [sum(s <= c for c in chambers) for s in triangles]
    a, b = min(multiplicity), max(multiplicity)
    factor = Q(4*len(chambers), len(triangles))
    assert a < b

    def compute(top):
        return {s: Q(sum(s <= c for c in top), comb(len(top[0]), len(s))*len(top))
                for layer in layers for s in layer}

    mu, nu = compute(chambers), compute(triangles)
    for layer in layers:
        for w in (mu, nu):
            assert sum(w[s] for s in layer) == 1
            for s in layer:
                assert w[s] == sum(w[t] for t in triangles if s <= t) / comb(3, len(s))
    for s in mu:
        assert factor*mu[s]/b <= nu[s] <= factor*mu[s]/a

    def delta(i, f):
        return sum((sum((f >> j) & 1 for j, s in enumerate(layers[i]) if s < t) % 2) << k
                   for k, t in enumerate(layers[i+1]))

    coboundaries = {0, (1 << len(layers[0]))-1}
    count = 0
    for i in (0, 1):
        layer = layers[i]
        cochains = range(1 << len(layer))
        images = {f: delta(i, f) for f in cochains}
        assert coboundaries == {f for f in images if not images[f]}
        norms = [{f: sum((w[s] for j, s in enumerate(layer) if f >> j & 1), Q(0))
                  for f in cochains} for w in (mu, nu)]
        for f in cochains:
            x, y = [min(t[f ^ g] for g in coboundaries) for t in norms]
            assert factor*x/b <= y <= factor*x/a
            if i == 0:
                assert delta(1, images[f]) == 0
            count += 1
        coboundaries = set(images.values())
    return len(mu), count


if __name__ == "__main__":
    print("local groups and intersections", patterns(), "relative faces", attachments(),
          "weights and cochains", weights())

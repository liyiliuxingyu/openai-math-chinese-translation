"""第 323 篇的有限概率空间与图副本复算。只使用有理数。"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations


def mass(x, p, width):
    return p**x.bit_count() * (1-p)**(width-x.bit_count())


def resample(labels, nu, rho, rare=False):
    """直接枚举 W 与源指标，独立求出后验，再核对 (2.2)–(2.5) 的有关量。"""
    m = max(x.bit_count() for x in labels)
    assert sum(nu) == 1 and len(labels) == len(nu) and min(nu) > 0
    mu = {w: mass(w, rho, 3) for w in range(8)}
    planted, joint, marginal, atoms = Counter(), Counter(), Counter(), Counter()
    failures = 0
    count = 0
    for w in mu:
        for c, ac in enumerate(labels):
            planted[w | ac] += mu[w]*nu[c]
            joint[w | ac, c] += mu[w]*nu[c]
    for w in mu:
        for c, ac in enumerate(labels):
            y = w | ac
            weights = [nu[b]/rho**ab.bit_count() if ab & ~y == 0 else 0
                       for b, ab in enumerate(labels)]
            z = sum(weights)
            assert planted[y] == mu[y]*z
            if rare:
                assert z > Q(1, 2)     # 因而小分母事件不发生
            for b, ab in enumerate(labels):
                post = joint[y, b]/planted[y]
                assert post == weights[b]/z
                if not post:
                    continue
                prob = mu[w]*nu[c]*post
                t = ab & ~w
                assert t & ~(ac & ab) == 0 and ab & ~(w | t) == 0
                marginal[b] += prob
                atoms[b, w & ~ab] += prob
                if 2*t.bit_count() > m:
                    failures += prob
                count += 1
    assert all(marginal[b] == v for b, v in enumerate(nu))
    # 核对外部坐标每个原子的独立性等式，不能把目标的条件分布当作原分布。
    for b, ab in enumerate(labels):
        for x in mu:
            if x & ab:
                continue
            base = sum(mu[w] for w in mu if w & ~ab == x)
            for ac in labels:
                value = sum(mu[w] for w in mu if w & ~ab == x and ab & ~(w | ac) == 0)
                assert value == base*rho**(ab & ~ac).bit_count()
            if rare:
                assert atoms[b, x] <= 2**(11*m)*nu[b]*base
    if rare:
        a = Q(1, 2**90)
        assert a/rho < Q(1, 3**50)
        for j in range(1, 8):
            assert sum(p for ab, p in zip(labels, nu) if not j & ~ab) <= a**j.bit_count()
        assert 0 < failures < Q(1, 3**(9*m))
    return count


def graphs():
    # 在四个有标号的顶点上用六位掩码表示边集。轨道消去一切自同构重数。
    edges = list(combinations(range(4), 2))
    ps = [tuple(1 << edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges)
          for p in permutations(range(4))]
    all_sets = range(64)
    copies = [{sum(bits[i] for i in range(6) if (s >> i) & 1) for bits in ps}
              for s in all_sets]
    pairs = cond = 0
    for f, orbit in enumerate(copies):
        aut = sum(sum(bits[i] for i in range(6) if f >> i & 1) == f for bits in ps)
        assert aut*len(orbit) == 24
        for q in (Q(1, 3), Q(1, 2)):
            expected = sum(mass(i, q, 6)*sum(not x & ~i for x in orbit) for i in all_sets)
            assert expected == len(orbit)*q**f.bit_count()
        for i, hosts in enumerate(copies):
            sizes = sum(not x & ~i for x in orbit)
            contain = [h for h in hosts if not f & ~h]
            assert Q(len(contain), len(hosts)) == Q(sizes, len(orbit))
            pairs += 1
            if not contain:
                continue
            for j in all_sets:
                lhs = Q(sum(not j & ~(h & ~f) for h in contain), len(contain))
                rhs = 0 if j & f else Q(sum(not (f | j) & ~h for h in hosts), len(contain))
                assert lhs == rhs
                cond += 1
    return pairs, cond


def capacities():
    # 容量减半、保持 16 倍间隔及容量降为零所需的迭代次数。
    for h in range(1, 4097):
        m, v = h, 16*h+1
        seen = set()
        for t in range(h.bit_length()):
            assert m == h // 2**t and m > 0 and m not in seen and v >= 16*m
            seen.add(m)
            m, v = m//2, v//2
        assert m == 0
    assert 2*17*3 < 128 and 128*16 == 2048 and 2048*3 == 6144


if __name__ == "__main__":
    labels = (0, 1, 1, 3, 6)
    total = sum(resample(labels, tuple(Q(x, 15) for x in (1, 2, 3, 4, 5)), p)
                for p in (Q(1, 3), Q(1, 2), Q(2, 3)))
    a = Q(1, 2**90)
    total += resample(tuple(range(8)), tuple(mass(w, a, 3) for w in range(8)), Q(1, 2), True)
    capacities()
    print("posterior triples", total, "copy and conditional ratios", graphs(), "capacities", 4096)

"""Exact finite comparisons for Sections 3–6. No asymptotic claim is tested."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

BASE = Path(__file__).resolve().parents[2]
HALF = F(1, 2)


def sources():
    for folder in ("original/0241/build", "translated/0241"):
        for part, snippets in {
            "initial": (r"r_e=\delta^2/2", r"\frac{\prod_{i=0}^{r}\binom{g_i}{z_i}}{\binom{n_b}{l}}",
                        r"\frac{\theta^r}{f_{n_b}(l)}", r"p_{\mathbfb}(j)=(j-1)m+\lfloorm/2\rfloor+b_j"),
            "block": (r"\prod_{v=0}^{s_*-1}(1-z^{2^v})",),
            "layout": (r"{\bf1}_{a\leu}-{\bf1}_{T+1-a<u}", r"(u-1)P_j+A_j+Y_{Gu}",
                       r"Y_{Gu}=V_{Gu}+H_{Gu}"),
        }.items():
            s = "".join((BASE / folder / "sections" / (part + ".tex")).read_text("utf8").split())
            for snippet in snippets:
                assert snippet in s, (folder, part, snippet)


def traces(word, delta):
    probs = Counter()
    for mask in product((0, 1), repeat=len(word)):
        ret = "".join(x for x, y in zip(word, mask) if y)
        probs[ret] += (1 - delta)**len(ret) * delta**(len(word) - len(ret))
    assert sum(probs.values()) == 1
    return probs


def marks(delta):
    silent = delta**2 / 2
    laws = []
    for block in ("01", "1"):
        trace = traces(block, delta)
        mark = {k: (p - (k == "") * silent) / (1 - silent) for k, p in trace.items()}
        assert min(mark.values()) >= 0 and sum(mark.values()) == 1
        # () and ("",) are different messages, although both project to "".
        msgs = {(): silent, **{(k,): (1 - silent) * v for k, v in mark.items()}}
        rebuilt = Counter()
        for msg, p in msgs.items():
            rebuilt["".join(msg)] += p
        assert msgs[()] > 0 and msgs[("",)] > 0 and rebuilt == trace
        laws.append(mark)
    ordinary, defect = laws
    z = {x: defect.get(x, 0) / p - 1 for x, p in ordinary.items()}
    assert sum(ordinary[x] * y for x, y in z.items()) == 0
    assert z[""] + 1 == (delta - silent) / silent and z["1"] + 1 == 1 / delta
    return ordinary, defect, z


def pairs():
    for k, delta in product((1, 2), (HALF, F(1, 3))):
        word = "01"
        a, b = [traces(word * j, delta) for j in (k, k + 1)]
        common = {x: min(a[x], b[x]) for x in a}
        mass = sum(common.values())
        omega = F(1, 16)
        assert mass >= omega
        u = Counter({x: p / mass for x, p in common.items()})
        joint = Counter()
        hidden = [Counter(), Counter()]
        for bit, (left, right) in enumerate(((a, b), (b, a))):
            residue = F(0)
            for x, y in product(left, right):
                h = omega**2 * u[x] * u[y]
                r = (left[x] * right[y] - h) / (1 - omega**2)
                assert r >= 0
                residue += r
                hidden[bit][x, y] = h * HALF
                joint[x + y] += HALF * (h + (1 - omega**2) * r)
            assert residue == 1
        assert hidden[0] == hidden[1] and sum(hidden[0].values()) == omega**2 / 2
        assert joint == traces(word * (2*k + 1), delta)


def gaps(n, tags):
    return [b - a - 1 for a, b in zip((0,) + tags, tags + (n + 1,))]


def binomial(g, z, theta):
    return 0 if z > g else comb(g, z) * theta**z * (1 - theta)**(g - z)


def ranks():
    ordinary, defect, score = marks(HALF)
    m, n = 4, 8
    cases = densities = 0
    for b1, b2 in product((-1, 0, 1), repeat=2):
        defects = (m // 2 + b1, m + m // 2 + b2)
        for l in range(n + 1):
            subsets = list(combinations(range(1, n + 1), l))
            theta = F(l, n)
            coeffs = Counter()
            for r in (1, 2):
                for tags in combinations(defects, r):
                    direct = Counter(tuple(s.index(x) + 1 for x in tags) for s in subsets
                                     if set(tags).issubset(s))
                    assert sum(direct.values()) == (comb(n - r, l - r) if l >= r else 0)
                    for v in combinations(range(1, l + 1), r):
                        g, z = gaps(n, tags), gaps(l, v)
                        w = F(direct[v], len(subsets))
                        assert w == F(prod(map(comb, g, z)), comb(n, l))
                        assert w == (theta**r / binomial(n, l, theta)
                                     * prod(binomial(a, b, theta) for a, b in zip(g, z)))
                        coeffs[v] += w
                        cases += 1
            if l > 3:
                continue
            total = F(0)
            for y in product(ordinary, repeat=l):
                prob = sum(prod((defect if i in defects else ordinary).get(c, 0)
                                for i, c in zip(s, y)) for s in subsets) * F(1, len(subsets))
                ratio = 1 + sum(w * prod(score[y[i-1]] for i in v) for v, w in coeffs.items())
                assert prob == ratio * prod(ordinary[c] for c in y)
                total += prob
                densities += 1
            assert total == 1
    print("rank probabilities", cases, "conditional list densities", densities)


def signs():
    for order in range(1, 10):
        a = [(-1)**i.bit_count() for i in range(2**order)]
        poly = [1]
        for _ in range(order):
            poly += [-t for t in poly]
        assert a == poly
        for k in range(order + 1):
            assert (sum(t * i**k for i, t in enumerate(a)) == 0) == (k < order)


def windows():
    # Each pair collection has two bits. Its centered sum is -1, 0 or 1.
    T, P, width, count = 8, 600, 32, 0
    pre = (P - width) // 2
    for centered in product((-1, 0, 1), repeat=T + T // 4):
        local, glob = centered[:T], centered[T:]
        pos = 0
        for u, h in enumerate(local, 1):
            before = pre + h + (glob[u-1] if u <= T // 4 else 0)
            after = P - width - pre - h - (glob[T-u] if T+1-u <= T // 4 else 0)
            v = sum(((a <= u) - (T+1-a < u)) * t for a, t in enumerate(glob, 1))
            assert pos + before == (u-1) * P + pre + v + h
            if T // 4 < u <= 3 * T // 4:
                assert v == sum(glob)
            pos += before + width + after
            count += 1
        assert pos == T * P
    print("window starts", count)


if __name__ == "__main__":
    sources()
    pairs()
    for delta in (HALF, F(1, 3), F(1, 5)):
        marks(delta)
    ranks()
    signs()
    windows()
    print("OK")


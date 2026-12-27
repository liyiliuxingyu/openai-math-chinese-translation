"""第 321 篇。精确有理小例，核验截断、计数及舍入恒等式。"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod


def support(w):
    return frozenset(i for i, x in enumerate(w) if x)


def below(v, i):
    return frozenset(j for j, x in enumerate(v) if x <= i)


@lru_cache(maxsize=None)
def cutoff(w, A, m, d):
    # 在各断点间解线性不等式，保留最大可行截断值。
    left = max([Q(0)]+[v for i, v in enumerate(w) if i not in A])
    nodes = sorted({left, Q(1)} | {x for x in w if x >= left})

    def slack(x):
        return sum(min(x, t)*(d-(j not in A)) for j, t in enumerate(w))-m*x

    candidates = [u for u in nodes if slack(u) >= 0]
    for a, b in zip(nodes, nodes[1:]):
        x, y = slack(a), slack(b)
        if x > 0 > y:
            candidates.append(a+(b-a)*x/(x-y))
    if not candidates:
        return None
    u = max(candidates)
    assert 0 <= u <= 1 and slack(u) >= 0
    R = frozenset(i for i, v in enumerate(w) if v > u)
    assert R <= A and d*len(R) <= m
    if u < 1:
        v = min(t for t in nodes if t > u)
        assert slack((u+v)/2) < 0
        assert slack(v)-slack(u) == (v-u)*(d*len(R)-m)
    return u, R


def truncations():
    cases = active = zero = interior = 0
    for nums in product(range(7), repeat=3):
        if sum(nums) != 6:
            continue
        w = tuple(Q(i, 6) for i in nums)
        for mask, m, i in product(range(8), range(4), range(1, 4)):
            A = frozenset(k for k in range(3) if mask >> k & 1)
            answer = cutoff(w, A, m, Q(1, 2**i))
            cases += 1
            if answer is not None:
                u, R = answer
                active += 1
                zero += u == 0
                interior += 0 < u < 1
    assert zero and interior
    return cases, active, zero, interior


def moves():
    # 三点三色。逐一列举原染色和逐点不大的新染色。
    colors = list(product((1, 2, 3), repeat=3))
    p = Q(1, 2*(256+256**2))
    pi = (0, p*256, p*256**2, Q(1, 2))
    assert sum(pi) == 1
    prob = {a: prod(pi[c] for c in a) for a in colors}
    assert sum(prob.values()) == 1
    pairs = groups = multiple = delayed = 0
    for nums in (((1, 1, 1),), ((1, 2, 0), (0, 1, 3), (1, 0, 1)),
                 ((5, 2, 1), (0, 1, 0)), ((1, 0, 0), (0, 1, 0), (0, 0, 1))):
        family = [tuple(Q(u, sum(w)) for u in w) for w in nums]
        grouped = defaultdict(list)

        def witness(z, m):
            for w in family:
                answers = [cutoff(w, below(z, i), m[i-1], Q(1, 2**i)) for i in (1, 2)]
                if all(r is not None for r in answers):
                    return w, answers
            return None

        for a in colors:
            good = False
            for w in family:
                mass = [sum(w[x] for x in below(a, i)) for i in (1, 2)]
                avg = sum(x*y for x, y in zip(a, w))
                assert avg == 1+sum(1-u for u in mass)
                if mass[0] >= Q(1, 2) and mass[1] >= Q(3, 4):
                    good = True
                    assert avg <= 2
            assert good == (witness(a, (0, 0)) is not None)
            if good:
                continue
            moves_ok = []
            for z in colors:
                if any(v > u for v, u in zip(z, a)):
                    continue
                m = tuple(len(below(z, i)-below(a, i)) for i in (1, 2))
                if witness(z, m) is None:
                    continue
                U = frozenset(x for x in range(3) if z[x] < a[x])
                assert U
                moves_ok.append((sum(a)-sum(z), z, U))
            chosen = {min(move for move in moves_ok if move[2] <= support(w)) for w in family}
            for w in family:
                assert any(U <= support(w) for _, _, U in chosen)
            for _, z, U in chosen:
                profile = tuple(sum((v, u) == (i, h) for v, u in zip(z, a))
                                for i, h in ((1, 2), (1, 3), (2, 3)))
                grouped[z, profile].append(a)
                pairs += 1
        for (z, profile), original in grouped.items():
            groups += 1
            multiple += len(original) > 1
            n12, n13, n23 = profile
            t = (n12+n13, n23)
            m = (n12+n13, n13+n23)
            w, answers = witness(z, m)
            R1, R2 = (ans[1] for ans in answers)
            assert len(original) <= comb(len(R1), t[0])*comb(t[0], n12)*comb(len(R2), t[1])
            for a in original:
                assert m == tuple(len(below(z, i)-below(a, i)) for i in (1, 2))
                rhs = prob[z]*(p/pi[1])**t[0]*(p/pi[2])**t[1]
                rhs *= pi[2]**n12*pi[3]**(n13+n23)
                assert p**sum(t)*prob[a] == rhs
                for x in range(3):
                    if z[x] == a[x]:
                        continue
                    i = z[x]
                    assert x in answers[i-1][1]
                    newer = list(z)
                    newer[x] += 1
                    assert newer[x] <= a[x]
                    for j in (1, 2):
                        assert below(newer, j) == below(z, j)-({x} if i == j else set())
                    delayed += 1
    assert multiple and delayed
    return pairs, groups, multiple, delayed


def rounding():
    B, D = 512, 256
    C = 25*B**4
    cases = lower = 0
    for r in (Q(1, 32), Q(1, 8), Q(1, 4)):
        p = r/C
        s = 0
        while p*sum(D**i for i in range(1, s+2)) <= Q(1, 2):
            s += 1
        pi = [p*D**i for i in range(1, s+1)]
        pi.append(1-sum(pi))
        y = [Q(B)**(4-i) for i in range(1, s+2)]
        mu = sum(a*b for a, b in zip(pi, y))
        assert Q(1, B**(s+1)) <= Q(1, D**(s+1)) < 4*p
        assert sum(pi) == 1 and min(pi) > 0 and mu <= 5*B**4*p == r/5
        for weights in ({(0,): Q(1, 2), (1,): Q(1, 2), (2,): Q(1, 2)},
                        {(): Q(1, 4), (0, 1): Q(1, 2), (1, 2): Q(1, 4)}):
            g = {S: a for S, a in weights.items() if S}
            assert sum(weights.values()) >= 1
            assert sum(v*r**len(S) for S, v in weights.items()) <= Q(1, 2)
            M = sum(g.values())
            w = [sum(v/len(S) for S, v in g.items() if x in S)/M for x in range(3)]
            assert M >= Q(1, 2) and sum(w) == 1
            mean = 0
            for a in product(range(1, s+2), repeat=3):
                avg = {S: Q(sum(a[x] for x in S), len(S)) for S in g}
                z = sum(v*prod(y[a[x]-1] for x in S) for S, v in g.items())
                mean += z*prod(pi[i-1] for i in a)
                score = sum(x*t for x, t in zip(w, a))
                assert score == sum(v*avg[S] for S, v in g.items())/M
                if score <= 2:
                    small = sum(g[S] for S in g if avg[S] <= 4)
                    assert z >= small >= M/2 >= Q(1, 4)
                    lower += 1
                cases += 1
            assert mean == sum(v*mu**len(S) for S, v in g.items()) <= Q(1, 10)
    return cases, lower


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请勿以 -O 或 -OO 运行此脚本")
    print("cutoffs", truncations())
    print("moves", moves())
    print("rounding", rounding())

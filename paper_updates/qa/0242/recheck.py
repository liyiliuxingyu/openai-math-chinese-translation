"""Exact small scheduling tests, with and without padding.

On ≤9 jobs any subset has a formula with at most 18 leaves (a union of
singleton rank intervals). Thus F is the power set on the examples here.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random

BASE = Path(__file__).resolve().parents[2]


def check_source():
    for folder, entry in (("original/0242/build", "paper"), ("translated/0242", "main")):
        for part, patterns in {
            entry: (r"\tau(u)<\tau(v)", "N=|J|=3T", r"L\cupZ\subseteqL'",
                    r"\A\bigl(L'\setminus(L\cupZ)\bigr)=\mathrm{true}", "O_K(N^{15K+13})"),
            "separators": (r"B_z(H)=P_z\cup\bigl(H\setminus\wDz\bigr)",),
            "descriptions": ("195+2=197", "205+4=209", "3+(205+2)=210"),
        }.items():
            text = "".join((BASE / folder / (part + ".tex")).read_text("utf8").split())
            for p in patterns:
                assert p in text, (folder, p)
    assert 15 * 10000 + 13 == 150013
    assert 5 * 39 == 195 and 197 + 209 == 406 and 210 + 1 < 500


def masks(w, k):
    bits = [1 << i for i in range(w.bit_length()) if w >> i & 1]
    return [sum(x) for x in combinations(bits, k)]


@lru_cache(None)
def triples(w):
    # Any reachable left set is a union of accepted gaps and triples.
    return [(left, z, w ^ left ^ z) for k in range(0, w.bit_count(), 3)
            for left in masks(w, k) for z in masks(w ^ left, 3)]


def closure(n, edges):
    pred = [0] * (1 << n)
    for a, b in sorted(edges):
        assert a < b
        pred[1 << b] |= (1 << a) | pred[1 << a]
    for w in range(1, len(pred)):
        bit = w & -w
        pred[w] = pred[w ^ bit] | pred[bit]
    return pred


def check_separators(slots, pred, counts):
    full = sum(slots)
    succ = {z: sum(1 << i for i in range(full.bit_length()) if pred[1 << i] & z)
            for z in slots}
    for s in range(full + 1):
        if pred[s] & ~s:
            continue
        left = 0
        for z in slots:
            right = full ^ (left | z)
            if not (left & ~s & ~pred[z] or right & s & ~succ[z]):
                assert pred[z] | (s & ~(succ[z] | z)) == left
                assert succ[z] | ((full ^ s) & ~(pred[z] | z)) == right
                counts["separator pairs"] += 1
            left |= z


def decide(n, edges, t, counts):
    counts["trials"] += 1
    size = 3 * t
    if size < n:
        return False
    full = (1 << size) - 1
    pred = closure(size, edges)
    schedules = {0: ()}
    for length in range(3, size + 1, 3):
        for w in masks(full, length):
            reachable = {}
            for left, z, right in triples(w):
                if pred[z] & z or pred[left] & (z | right) or pred[z] & right:
                    continue
                # A previous state appears in (3.1) only via its L union Z.
                prefix = None
                for used, path in reachable.items():
                    if not used & ~left and (left ^ used) in schedules:
                        prefix = path + schedules[left ^ used]
                        counts["transitions"] += 1
                        counts["nonempty gaps"] += int(used != left)
                        break
                if prefix is None:
                    prefix = schedules.get(left)
                if prefix is None:
                    continue
                witness = prefix + (z,)
                reachable[left | z] = witness
                if right in schedules and (w not in schedules or not right):
                    schedules[w] = witness + schedules[right]
    if full not in schedules:
        return False
    slots = schedules[full]
    assert len(slots) == t and all(z.bit_count() == 3 for z in slots)
    assert all(sum(z >> i & 1 for z in slots) == 1 for i in range(size))
    times = [next(j for j, z in enumerate(slots) if z >> i & 1) for i in range(n)]
    assert all(times[a] < times[b] for a, b in edges)
    assert all(times.count(j) <= 3 for j in range(t))
    counts["witnesses"] += 1
    check_separators(slots, pred, counts)
    return True


def direct(n, edges, t):
    # No padding, transitive closure or dynamic programming.
    return any(all(x.count(i) <= 3 for i in range(t))
               and all(x[a] < x[b] for a, b in edges)
               for x in product(range(t), repeat=n))


def instances():
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for m in range(1 << len(pairs)):
            yield n, [edge for i, edge in enumerate(pairs) if m >> i & 1]
    rng = Random(242)
    for n in range(6, 10):
        pairs = list(combinations(range(n), 2))
        for m in (0, 1, 2, 3, 4, 6, 10, len(pairs)):
            yield n, rng.sample(pairs, m)


if __name__ == "__main__":
    check_source()
    counts = Counter()
    for n, edges in instances():
        counts["graphs"] += 1
        dt = range(1, min(n, 3) + 1)
        results = [decide(n, edges, t, counts) for t in dt]
        exact = [direct(n, edges, t) for t in dt]
        assert results == exact, (n, edges, results, exact)
        if any(exact):
            assert results.index(True) + 1 == min(t for t, yes in zip(dt, exact) if yes)
            counts["minima at most 3"] += 1
    assert counts["nonempty gaps"] and counts["separator pairs"]
    print(dict(counts))


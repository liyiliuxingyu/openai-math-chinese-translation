"""Finite examples from §§1–3. No claim about the asymptotic reduction."""
from itertools import product
from fractions import Fraction


def thresholds():
    # Definition 1.2. Compare implications with allowed closed intervals on a mesh.
    eps = Fraction(1, 8)
    mesh = [Fraction(x, 16) for x in range(17)]
    total = 0
    for x, y, z in product(mesh, repeat=3):
        for low, high, positive, negative in (
            (x > y+eps, x < y-eps, x+eps < y, x-eps > y),
            (max(x, y) <= eps, max(x, y) >= 1-eps,
             x >= 1-eps or y >= 1-eps, x <= eps and y <= eps),
            (min(x, y) <= eps, min(x, y) >= 1-eps,
             x >= 1-eps and y >= 1-eps, x <= eps or y <= eps),
            (x >= 1-eps, x <= eps, x <= eps, x >= 1-eps),
        ):
            allowed = (1-eps if high else 0) <= z <= (eps if low else 1)
            implications = (not positive or z >= 1-eps) and (not negative or z <= eps)
            assert allowed == implications
            total += 1
    # Increasing tolerance activates a Boolean constraint for this same pair.
    x, z = Fraction(3, 32), Fraction(0)
    assert Fraction(1, 16) < x <= eps and z < 1-eps
    return total


def masks(order):
    values = [0]
    for i in order:
        values.append(values[-1] | (1 << i))
    return values


def macrograph(n, successor, predecessor):
    # Truth-table gates of arity n <= 2, followed by separate terminal copies.
    # The occupied positions are determined by the stage even when their value is 0.
    h = 8*n
    mask = (1 << n)-1
    xset = range(mask+1)
    forward = list(range(h))
    reverse = forward[3*n:6*n] + forward[:3*n] + forward[6*n:]
    f, r = masks(forward), masks(reverse)

    def tape(x, y, z, t):
        return x | y << n | y << (2*n) | z << (3*n) | t << (4*n) | t << (5*n)

    u = [tape(x, successor[x], successor[x], predecessor[successor[x]]) for x in xset]
    v = [tape(predecessor[y], successor[predecessor[y]], y, predecessor[y]) for y in xset]

    def stop(error):
        return h if not error else 5*n + (error & -error).bit_length()-1

    kf = [stop(predecessor[successor[x]] ^ x) for x in xset]
    kr = [stop(successor[predecessor[y]] ^ y) for y in xset]
    stages = [set() for _ in range(4*h+1)]
    for x in xset:
        if kf[x] < h:
            continue
        y = successor[x]
        for j in range(kf[y]+1):
            stages[j].add((u[x], u[y] & f[j]))
        for j in range(kr[x]+1):
            stages[2*h-j].add((v[x] & r[j], u[x]))
        for j in range(h+1):
            stages[2*h+j].add((u[x] & f[j], u[x]))
            stages[4*h-j].add((u[x], u[x] & f[j]))
    assert stages[0] == stages[-1]
    assert stages[h] == {(v[y], u[y]) for y in xset if kr[y] == kf[y] == h}

    def step(c, a, b, advance):
        if c < h:
            bit = 1 << c
            y = (a >> (2*n)) & mask
            return a, b | (u[y] & bit) if advance else b & ~bit
        if c < 2*h:
            bit = 1 << reverse[2*h-c-1]
            y = b & mask
            return (a & ~bit if advance else a | (v[y] & bit)), b
        if c < 3*h:
            bit = 1 << (c-2*h)
            return (a | (b & bit) if advance else a & ~bit), b
        bit = 1 << (4*h-c-1)
        return a, b & ~bit if advance else b | (a & bit)

    count = edges = source = sink = 0
    for s in range(4*h):
        c = (s-1) % (4*h)
        for a, b in stages[s]:
            count += 1
            nxt, prev = step(s, a, b, True), step(c, a, b, False)
            out, inc = nxt in stages[s+1], prev in stages[c]
            assert out or inc
            if out:
                assert step(s, *nxt, False) == (a, b)
                assert (nxt[0] ^ a).bit_count() + (nxt[1] ^ b).bit_count() <= 1
                edges += 1
            else:
                y = (a >> (2*n)) & mask
                assert y != 0 and predecessor[successor[y]] != y and s == kf[y] < h
                sink += 1
            if inc:
                assert step(c, *prev, True) == (a, b)
            else:
                y = b & mask
                assert successor[predecessor[y]] != y and s == 2*h-kr[y]
                if y == 0:
                    assert (s, a, b) == (2*h-kr[0], v[0] & r[kr[0]], u[0])
                    source += 1
    assert source == 1 and sink >= 1 and count <= 4*h*(1 << n)
    return count, edges, sink


def endpoints():
    samples = total = arrows = sinks = 0
    for n in (1, 2):
        size = 1 << n
        functions = list(product(range(size), repeat=size))
        for s in functions:
            if s[0] == 0:
                continue
            for p in functions:
                if p[0] or p[s[0]]:
                    continue
                v, e, k = macrograph(n, s, p)
                samples += 1
                total += v
                arrows += e
                sinks += k
    assert samples == 3074 and total == arrows+sinks
    return samples, total, arrows, sinks


def labelled_moves():
    # Check the labels and inverses, including repeated labels, for composite moduli.
    checks = 0
    for n in range(1, 31):
        for swap, shift in product((False, True), repeat=2):
            def move(pair, direction):
                x, y = pair[::-1] if swap else pair
                out = (x+direction*(2*y+shift)) % n, y
                return out[::-1] if swap else out
            for p in product(range(n), repeat=2):
                assert move(move(p, 1), -1) == move(move(p, -1), 1) == p
                checks += 2
    return checks


if __name__ == '__main__':
    print('gate comparisons:', thresholds())
    print('instances, vertices, directed edges, sinks:', endpoints())
    print('labelled inverse checks:', labelled_moves())

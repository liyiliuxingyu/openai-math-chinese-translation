"""第 1–6 节的小规模例检。仅检验列出的有限情形，不验证渐近结论。"""
from itertools import product
from fractions import Fraction
from math import prod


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


def transforms():
    # 第 4 节。模 257，3 的阶为 256。逐个标准基向量比较各级蝶形与求和公式。
    p, g = 257, 3
    assert pow(g, 128, p) == p-1 and pow(g, 256, p) == 1
    tests = 0
    for v in range(1, 9):
        d = 1 << v
        root = pow(g, 256//d, p)
        rev = [int(format(i, f'0{v}b')[::-1], 2) for i in range(d)]
        for j in range(d):
            a = [int(rev[z] == j) for z in range(d)]
            w = [int(z == j) for z in range(d)]
            for level in range(1, v+1):
                step = 1 << level
                half = step//2
                for start in range(0, d, step):
                    for t in range(half):
                        u, z = start+t, start+t+half
                        b = a[z]*pow(root, t*d//step, p)
                        a[u], a[z] = (a[u]+b) % p, (a[u]-b) % p
                        w[u], w[z] = (w[u]+w[z]) % p, (w[u]-w[z]) % p
            for y in range(d):
                assert a[y] == pow(root, j*y, p)
                assert w[y] == (-1)**((j & y).bit_count() % 2) % p
                tests += 1
    return tests


def lagrange():
    # 对长度 256 的所有标准基向量，用两个对角因子和三次窗口求和实现循环卷积。
    p, m, h = 257, 256, 8
    omega = pow(3, m//h, p)
    inv = pow(h, -1, p)
    tests = 0
    for j in range(h):
        coeff = [inv*pow(omega, -j*a, p) % p for a in range(h)]
        for i in range(h):
            assert sum(c*pow(omega, i*a, p) for a, c in enumerate(coeff)) % p == (i == j)
        for z in range(m):
            f = [0]*m
            f[z] = pow(omega, j*z, p)
            for offset in (1, 2, 4):
                f = [(v+f[(w-offset) % m]) % p for w, v in enumerate(f)]
            for w, u in enumerate(f):
                index = (w-z) % m
                expected = coeff[index] if index < h else 0
                assert u*inv*pow(omega, -j*w, p) % p == expected
                tests += 1
    return tests


def edit():
    # 第 5 节。在 F_7 中用多项式 x*x*y*3 检查重复出现、常因子和旧值同步读取。
    # 先按各次出现枚举子集，再与逐点重新求值比较。仅检验主项代数，未构造编码器。
    masks = range(16)
    def table(x, y):
        values = (x, x, y, 3)
        return [prod(t for i, t in enumerate(values) if s & (1 << i)) % 7 for s in masks]

    tests = 0
    for x, y, dx, dy in product(range(7), repeat=4):
        before = table(x, y)
        after = table(x+dx, y+dy)
        change = table(dx, dy)
        for s in masks:
            delta = sum(before[s ^ a]*change[a] for a in range(1, 8) if a & s == a)
            assert (before[s]+delta) % 7 == after[s]
            tests += 1
    return tests


def clipped_mean():
    # 第 6 节。四个副本，一个分量，A=(I+J)/2，取 κ=1/2。
    # 网格步长为 1/2，分子按 16 倍存放，比较两边的平方和，避免浮点误差。
    def clip(x):
        return min(32, max(-16, x))

    trials = 0
    for x in product(range(-16, 33, 8), repeat=4):
        mu = sum(x)//4
        averaged = [(v+mu)//2 for v in x]
        spread = sum((v-mu)**2 for v in x)
        for shift in range(-32, 33, 8):
            err = sum((v-clip(a+shift))**2 for v, a in zip(x, averaged))
            assert spread <= 4*err
            assert len(x)*(mu-clip(mu+shift))**2 <= 4*err
            trials += 1
    return trials


if __name__ == '__main__':
    print('gate comparisons:', thresholds())
    print('instances, vertices, directed edges, sinks:', endpoints())
    print('labelled inverse checks:', labelled_moves())
    print('Fourier and Walsh entry pairs:', transforms())
    print('Lagrange convolution entries:', lagrange())
    print('simultaneous primary updates:', edit())
    print('replica clipping trials:', clipped_mean())

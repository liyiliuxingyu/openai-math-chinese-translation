"""第 1–11 节及附录 A的小规模例检。仅检验列出的有限情形，不验证渐近结论。"""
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


def boolean_difference():
    # 三比特上的全部布尔函数。由取值反演多重线性系数，再比较所有平移差的次数。
    points = range(8)
    def coeff(f):
        return [sum(f[y] for y in points if y & x == y) % 2 for x in points]

    def degree(c):
        return max((x.bit_count() for x in points if c[x]), default=-1)

    checks = 0
    for f in product(range(2), repeat=8):
        c = coeff(f)
        for x in points:
            assert sum(c[y] for y in points if y & x == y) % 2 == f[x]
        for h in points:
            df = [f[x ^ h] ^ f[x] for x in points]
            assert degree(coeff(df)) <= max(-1, degree(c)-1)
            checks += 1
    return checks


def radix_shifts():
    # 分别取 L 和 C 的全部张量积标准基。移位直接截断，拉回按进位、借位各自计算。
    checks = 0
    for b, a in product((2, 3, 4), (1, 2, 3)):
        digits = [tuple(x // b**s % b for s in range(a)) for x in range(b**a)]
        for j, mask in enumerate(digits):
            for k, point in enumerate(digits):
                plus = minus = 0
                for r in range(a):
                    if mask[r+1:] != point[r+1:]:
                        continue
                    plus += (mask[r] == point[r]-1 and
                             all(mask[s] == b-1 and point[s] == 0 for s in range(r)))
                    minus += (mask[r] == point[r]+1 and
                              all(mask[s] == 0 and point[s] == b-1 for s in range(r)))
                assert plus == (j+1 == k) and minus == (j-1 == k)
                checks += 2
    return checks


def multiply(x, y):
    # F_8 = F_2[X]/(X^3 + X + 1)
    z = 0
    for _ in range(3):
        if y & 1:
            z ^= x
        y >>= 1
        x = (x << 1) ^ (0b1011 if x & 4 else 0)
    return z


def projection_stacks():
    # 检查单轴栈的闭式、递推和两种进度更新。9 个槽位包括充零区。
    field = range(8)
    g = 2
    orbit = [1]
    for _ in range(6):
        orbit.append(multiply(g, orbit[-1]))
    assert sorted(orbit) == list(range(1, 8)) and multiply(g, orbit[-1]) == 1
    step = [1 ^ multiply(g, x ^ 1) for x in field]
    assert sorted(step) == list(field)
    f = [1]*8
    checks = 0
    for _ in range(7):  # 全部单项式 1, Z, ..., Z^6
        before = [[0]*9 for x in field]
        for t in range(8):
            c = [[0]*9 for x in field]
            for x in field:
                for j in range(t):
                    c[x][j] = f[1 ^ multiply(orbit[t-1-j], x ^ 1)]
            for x in field:
                projected = 0
                for j, v in enumerate(c[x]):
                    tail = c[step[x]][j+1] if j+1 < 9 else 0
                    assert v == tail ^ (f[x] if j == t-1 else 0)
                    if t > 0:
                        if j:
                            up = before[x][j-1]
                        else:
                            up = f[x] if t == 1 else before[step[x]][0]
                        assert up == v
                        assert before[x][j] == (c[x][j+1] if j+1 < 9 else 0)
                    projected ^= v
                    checks += 1
                if t == 7:
                    assert projected == f[1]
            before = c
        f = [multiply(x, v) for x, v in enumerate(f)]
    return checks


def line_masks():
    # 仅核对 ℓ=2 时的系数编码公式。用 Horner 法独立计算直线取值。
    checks = 0
    field = range(8)
    for c in product(field, repeat=4):
        for t in field:
            direct = 0
            for v in reversed(c):
                direct = v ^ multiply(t, direct)
            contracted = 0
            for j, a in enumerate((1, t)):
                for l, b in enumerate((1, multiply(t, t))):
                    contracted ^= multiply(a, multiply(b, c[j+2*l]))
            assert contracted == direct
            checks += 1
    return checks


def bilinear_tables():
    # 两个二维 F_2 变量。遍历全部双线性函数，包括零，并分别遍历拆分值。
    checks = 0
    pts = range(4)
    for matrix in range(16):
        table = [[sum((matrix >> (2*i+j) & 1) * (x >> i & 1) * (y >> j & 1)
                      for i, j in product(range(2), repeat=2)) % 2 for y in pts] for x in pts]
        weight = sum(map(sum, table))
        assert (weight >= 4 if matrix else weight == 0)
        for x, y, r, s in product(pts, repeat=4):
            bit = table[r][s] ^ table[x ^ r][s] ^ table[r][y ^ s] ^ table[x ^ r][y ^ s]
            assert bit == table[x][y]
            checks += 1
    return checks


def clipped_arithmetic():
    # 第 9 节，用有理数复核精细直接误差界的理想恒等式，另查任意 p,n 时的粗界。
    zero, one = Fraction(0), Fraction(1)
    xx = [Fraction(i, 16) for i in range(17)]
    ts = [Fraction(i, 8) for i in range(1, 9)]
    sums = []
    for k in range(17):
        x = [one]*k + [zero]*(16-k)
        a = zero
        for v in x:
            a = min(one, a+v/16)
        assert 3*a-1 == sum(3*v-1 for v in x)/16
        sums.append(a)
    checks = exact = 0
    for a, t, p, n in product(sums, ts, xx, xx):
        h = max(min(a+t*p, one)-t*n, zero)
        checks += 1
        assert abs(h-a) <= 2*t
        if p*n == 0:
            assert 3*h-1 == min(2, max(-1, 3*a-1+3*t*(p-n)))
            exact += 1
    return checks, exact


def chord_bound():
    # 对长度 4 的三个二元字，清除平方距离中的分母 4·16²。
    checks = 0
    for a, b, c in product(range(16), repeat=3):
        unequal = (a ^ b).bit_count()
        for s in range(17):
            dist = sum(((16-s)*((a >> j) & 1)+s*((b >> j) & 1)
                        -16*((c >> j) & 1))**2 for j in range(4))
            assert dist >= min(s, 16-s)**2*unequal
            checks += 1
    return checks


def vertical():
    # 第 10 节。m=2，H_* 为零。前一块取 (x,x)，第四块取 (μ-y,μ+y)，
    # 另外两块为零。在竖直段处 T=-e。以 (向上系数，向内系数) 表示场。
    tau = Fraction(1, 4096)
    beta = tau/4
    radii = [tau*j/16 for j in range(65)] + [Fraction(i, 8) for i in range(1, 17)]
    means = {Fraction(i, 16) for i in range(8, 33)} | {2-tau/16}
    directions = ((0, 1, 1), (3, 4, 5), (4, 3, 5), (1, 0, 1))
    count = clipped = 0
    for r, mu, (u, z, d) in product(radii, sorted(means), directions):
        x, y = r*u/d, r*z/d
        assert x*x+y*y == r*r
        if mu+y > 2 or mu-y < -1:
            continue
        h = min(1, 2*mu-1)
        # 直接用 Φ 的四段定义，在公共边界上同时取两边。
        phi = []
        if r <= tau:
            phi.append((r/tau-1, 1/tau))
        if tau <= r <= 2*tau:
            phi.append((r/tau-1, (2*tau-r)/(tau*r)))
        if 2*tau <= r <= 3*tau:
            phi.append(((3*tau-r)/tau+(r-2*tau)/tau, 0))
        if r >= 3*tau:
            phi.append((1, 0))
        assert len(set(phi)) == 1
        b, w = phi[0]
        w += h
        # 独立按外部的系数表计算。
        expected = (1/tau if r <= tau else (2/r-1/tau if r <= 2*tau else 0))
        assert (b, w) == (min(1, r/tau-1), expected+h)
        assert abs(b) <= 1 and 0 <= w <= 1/tau+1 and 2*(b*b+w*w*r*r) >= 1
        if mu == Fraction(1, 2):
            assert (b, w) == phi[0]
        if mu == 2 and not r:
            assert b == -1
        # 按实际分量作截断，检查这一组参数在外部情形的证明中相应的下界。
        def motion(v, speed):
            return min(2, max(-1, v+beta*speed))-v
        horizontal = motion(x, -w*x)
        lower = motion(mu-y, b+w*y)
        upper = motion(mu+y, b-w*y)
        norm2 = horizontal**2 + (lower**2+upper**2)/2
        assert horizontal == -beta*w*x
        assert norm2 >= (beta*tau/4)**2
        clipped += (upper != beta*(b-w*y) or lower != beta*(b+w*y))
        count += 1
    assert clipped > 0
    return count, clipped


def ternary_gates():
    # 用 -1 表示 ⊥。分别构造可实现的像和按定义给出的关系。
    alphabet = (-1, 0, 1)
    neg = lambda x: alphabet if x == -1 else (1-x,)
    tested = purify = 0
    for u, v, w in product(alphabet, repeat=3):
        actual = set()
        for a, b in product(neg(u), neg(v)):
            actual.update((1,) if 1 in (a, b) else (0,) if a == b == 0 else alphabet)
        expected = (0,) if u == v == 1 else (1,) if 0 in (u, v) else alphabet
        assert (w in actual) == (w in expected)
        tested += 1
        forced = (u == -1 or u == v == w) and (v != -1 or w != -1)
        purify += int(forced)
    assert purify == 8+2
    return tested, purify


def relative_nash():
    # 取两行、两列，收益的符号按行、列参与者区分。
    n = 0
    eps = Fraction(1, 4)
    mesh = [Fraction(j, 4) for j in range(5)]
    for entries, p, q, sign in product(product((0, 1, 2), repeat=4), mesh, mesh, (1, -1)):
        a, b, c, d = (sign*u for u in entries)
        payoff = p*q*a+p*(1-q)*b+(1-p)*q*c+(1-p)*(1-q)*d
        if sign == 1:
            best = max(q*a+(1-q)*b, q*c+(1-q)*d)
            threshold = (1-eps)*best
        else:
            best = max(p*a+(1-p)*c, p*b+(1-p)*d)
            threshold = (1+eps)*best
        assert (payoff >= threshold) == (best-payoff <= eps*abs(best))
        n += 1
    return n


def triangle_and_discount():
    # 三角形的每条边按方向计入端点奖励。检验两种状态控制者。
    n = 0
    rewards = [Fraction(j, 8) for j in range(-8, 9)]
    for x, y, c in product(rewards, rewards, (1, 2)):
        a, b, d = (-y, x+y, 0) if c == 1 else (x, 0, x+y)
        r = ((a+b)*Fraction(1, 2), (d-a)*Fraction(1, 2), (-b-d)*Fraction(1, 2))
        assert r == (x/2, y/2, -(x+y)/2)
        assert sum(r) == 0 and max(map(abs, r)) <= 1
        assert d == 0 if c == 1 else b == 0
        n += 1
    # 在两个状态上直接求解归一化的折扣方程，让两个折扣下的价值逐分量比较。
    beta = Fraction(1, 16)
    def value(g, p, q, r):
        a, b, c, d = 1-g*p, -g*(1-p), -g*q, 1-g*(1-q)
        f = (1-g)/(a*d-b*c)
        return f*(d*r[0]-b*r[1]), f*(a*r[1]-c*r[0])
    m = 0
    mesh = [Fraction(j, 4) for j in range(5)]
    for p, q, r, g in product(mesh, mesh, product(mesh, repeat=2),
                              (beta, Fraction(1, 4), Fraction(1, 2), Fraction(63, 64))):
        tau = beta*(1-g)/(g*(1-beta))
        assert 0 < tau <= 1
        assert value(g, 1-tau+tau*p, tau*q, r) == value(beta, p, q, r)
        m += 1
    return n, m


def progress_paths():
    # 用阶段序号表示循环群元素；只检验附录的路径扩充分支。
    m = 63
    q = 4
    vertices = set()
    for c in range(m):
        path = [((c-1) % m, 1, j) for j in reversed(range(q))]
        path += [(c, 0, j) for j in range(q)]
        assert vertices.isdisjoint(path) and len(set(path)) == 2*q
        vertices.update(path)
        nxt = (c, 1, q-1)
        for (x, u, i), (y, v, j) in zip(path, path[1:]+[nxt], strict=True):
            if u == v:
                assert x == y and j-i == 1-2*u
            elif u == 1:
                assert i == j == 0 and y == (x+1) % m
            else:
                assert i == j == q-1 and x == y
    assert len(vertices) == 2*q*m
    return len(vertices)


if __name__ == '__main__':
    print('gate comparisons:', thresholds())
    print('instances, vertices, directed edges, sinks:', endpoints())
    print('labelled inverse checks:', labelled_moves())
    print('Fourier and Walsh entry pairs:', transforms())
    print('Lagrange convolution entries:', lagrange())
    print('simultaneous primary updates:', edit())
    print('replica clipping trials:', clipped_mean())
    print('Boolean finite differences:', boolean_difference())
    print('radix pullback entries:', radix_shifts())
    print('stack entries:', projection_stacks())
    print('coefficient contractions:', line_masks())
    print('bilinear splits:', bilinear_tables())
    print('coarse and fine clipped arithmetic:', clipped_arithmetic())
    print('binary chord bounds:', chord_bound())
    print('vertical samples, with clipping:', vertical())
    print('ternary gate triples, allowed PURIFY triples:', ternary_gates())
    print('relative Nash sign checks:', relative_nash())
    print('triangle edge allocations, discounted values:', triangle_and_discount())
    print('cyclic progress labels:', progress_paths())


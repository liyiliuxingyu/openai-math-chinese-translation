"""第 250 篇的独立复算。只用整数和有理数，不调用浮点 FFT。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

counts = Counter()
rng = Random(250)


def constants():
    """独立重算连线数、维数余量和归一化递推乘子的对数区间。"""
    h = 100
    v, m = comb(h, 3), h**3
    pairs = sum(comb(3, j)*comb(h-3, 3-j) for j in (0, 2))
    slots = 3*v*v
    W = 2*v**3 + slots*(v*pairs+h+1)
    margin = 2*v**3 - 2*slots*(h+1)*h
    assert (v, pairs, W) == (161700, 147731, 1873807244643542670000)
    assert W*m-margin == 1873807244636671267308000000
    assert margin == 6871402692000000 and W.bit_length() == 71
    padded = 1 << W.bit_length()
    eps = F(margin, m*padded)
    assert eps == F(1717850673, 590295810358705651712) > F(28, 10**13)

    # 2 atanh(z) = log((1+z)/(1-z)). Bound the omitted positive tail geometrically.
    def bounds(z, k=35):
        lo = 2*sum(z**(2*j+1)/(2*j+1) for j in range(k))
        return lo, lo + 2*z**(2*k+1)/((2*k+1)*(1-z*z))

    log_m = [6*(3*u+v) for u, v in zip(bounds(F(1, 3)), bounds(F(1, 9)))]
    loss = bounds(eps/(2-eps), 3)
    assert 0 < log_m[0] < log_m[1] < 14
    low, high = 1-loss[1]/log_m[0], 1-loss[0]/log_m[1]
    digits = "99999999999978935615699598"
    assert int(digits) <= low*10**len(digits) < high*10**len(digits) < int(digits)+1
    assert high < 1-F(2, 10**13)
    print("W, Δ, θ", W, margin, "0."+digits+"…")


def scalar_network(h):
    """按八行更新及其逆逐步运行。对辅助初值及中间值全程使用精确分数。"""
    triples = list(map(frozenset, combinations(range(h), 3)))
    neighbors = [(s, t) for s in triples for t in triples if len(s & t) % 2 == 0]
    # Check RG + JV = I entry by entry without assuming cancellation.
    for s, t in product(triples, repeat=2):
        rg = sum(j in t for j in s)-1
        jv = sum(1-len(s & w) for u, w in neighbors if u == s and w == t)
        assert rg+jv == 2*int(s == t)
        counts["RG+JV entries"] += 1

    def values(keys):
        return {k: F(rng.randrange(-20, 21), 3) for k in keys}

    def invoke(x, y, inverse):
        a, c = values(neighbors), values(range(h+1))
        saved = x.copy(), y.copy(), a.copy(), c.copy()
        for row in (reversed(range(8)) if inverse else range(8)):
            sign = (-1 if inverse else 1) * (-1 if row in (0, 1, 6, 7) else 1)
            if row in (0, 5):
                for s, t in neighbors:
                    y[s] += sign*(1-len(s & t))*a[s, t]/2
            if row in (1, 4):
                for s in triples:
                    y[s] += sign*(sum(c[j] for j in s)-c[h])/2
            if row in (2, 7):
                for s, t in neighbors:
                    a[s, t] += sign*x[t]
            if row in (3, 6):
                for t in triples:
                    for j in t:
                        c[j] += sign*x[t]
                    c[h] += sign*x[t]
        assert x == saved[0] and a == saved[2] and c == saved[3]
        assert all(y[t] == saved[1][t]+(-1 if inverse else 1)*x[t] for t in triples)
        counts["eight-row invocations"] += 1

    for _ in range(3):
        X, Y = values(triples), values(triples)
        old = X.copy(), Y.copy()
        invoke(X, Y, False)
        invoke(Y, X, True)
        invoke(X, Y, False)
        assert (X, Y) == ({s: -y for s, y in old[1].items()}, old[0])


def frames(m):
    # The two normalized Walsh factors give a denominator 2^m.
    # Use Gaussian integers encoded as pairs for the phases.
    addr = range(1 << m)
    parity = lambda x, z: (x & z).bit_count() % 2
    units = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    for z in addr:
        wt = z.bit_count()
        if wt % 2 == 0:
            continue
        for x in addr:
            p = parity(x, z)
            other = (x ^ (p*z)).bit_count()
            assert (other+p*wt-x.bit_count()) % 4 == 0
            assert (other-p*wt-x.bit_count()-2*p) % 4 == 0
            counts["odd direction/column phases"] += 1
        for delta in addr:
            sums = [0, 0]
            for x in addr:
                for j, coeff in enumerate(units[(wt*parity(x, z)) % 4]):
                    sums[j] += coeff*(-1)**parity(x, delta)
            a, b = (1, 1), (1, -1)
            if wt % 4 == 3:
                a, b = b, a
            expected = a if delta == 0 else b if delta == z else (0, 0)
            assert tuple(2*s for s in sums) == tuple(v*len(addr) for v in expected)
            counts["Walsh conjugations by offset"] += 1


def replay():
    # A second forward sweep omits every source edge, including the direct reads.
    for g in range(1, 17):
        for _ in range(8):
            e = 4
            edges = [[(rng.randrange(e+i), rng.randrange(-3, 4)) for _ in range(2)]
                     for i in range(g)]
            x = [rng.randrange(-5, 6) for _ in range(e)]
            z = [x[i % e]+i for i in range(g)]
            data = x+z
            readers = list(range(e+g))+[None]
            y = [sum(x)-i for i in range(len(readers))]
            direct = x.copy()
            for preds in edges:
                direct.append(sum(direct[j]*c for j, c in preds))
            expected = [v+(0 if j is None else direct[j]) for v, j in zip(y, readers)]
            size = 0
            for full in (True, False):
                for step in (1, -1):
                    for i in (range(g) if step == 1 else reversed(range(g))):
                        for j, c in edges[i]:
                            if full or j >= e:
                                data[e+i] += step*c*data[j]
                                size += 1
                    if step == 1:
                        for i, j in enumerate(readers):
                            if j is not None and (full or j >= e):
                                y[i] += (1 if full else -1)*data[j]
                                size += 1
                assert data == x+z
            assert y == expected and size <= 8*g+2*len(y)
            counts["borrowed-coordinate DAGs"] += 1


def newton(r):
    """Evaluate identities in Z[z]/(z^r-1), clearing the Newton denominators.

    Evaluation at a primitive root is then valid. For 0 < j < r none of
    1-z^j vanish there. Clearing all denominators avoids numerical tests.
    """
    def mono(i, c=1):
        return [c*int(j == i % r) for j in range(r)]

    def add(a, b):
        return [x+y for x, y in zip(a, b)]

    def mul(a, b):
        out = [0]*r
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[(i+j) % r] += x*y
        return out

    one = mono(0)
    H = [one]
    for j in range(1, r):
        H.append(mul(H[-1], add(one, mono(j, -1))))
    N = []
    for i in range(r):
        row = [one]
        for j in range(1, r):
            row.append(mul(row[-1], add(mono(i), mono(j-1, -1))))
        for k in range(r):
            if k > i:
                assert row[k] == mono(0, 0)
            else:
                assert mul(row[k], H[i-k]) == mul(H[i], mono(k*(k-1)//2, (-1)**k))
        N.append(row)
    # Simultaneously accumulate numerator and product of the diagonal
    # factors. The identity already holds in the cyclic polynomial ring.
    for i, j in product(range(r), repeat=2):
        den, num = one, mono(0, 0)
        for k in range(r):
            num = add(mul(N[k][k], num), mul(den, mul(N[i][k], N[j][k])))
            den = mul(den, N[k][k])
        assert num == mul(mono(i*j), den)
        counts["Newton entries"] += 1


def toeplitz(v):
    """Check every nonempty rectangular subblock of the cross update."""
    p = v//2
    h = [F(-2, 3)]+[F(rng.randint(-4, 4)) for _ in range(1, v)]
    g = [1/h[0]]
    for i in range(1, v):
        g.append(-sum(h[j]*g[i-j] for j in range(1, i+1))/h[0])
    E = {(i, j): sum(h[i-t]*g[t-j] for t in range(j, p))
         for i in range(p, v) for j in range(p)}
    for (i, j) in E:
        assert sum(E[i, t]*h[t-j] for t in range(j, p)) == h[i-j]
    for (i0, i1), (j0, j1) in product(combinations(range(p, v+1), 2), combinations(range(p+1), 2)):
        a, e = i1-i0, j1-j0
        m = [[E[i, j] for j in range(j0, j1)] for i in range(i0, i1)]
        u, w = [-h[i-p] for i in range(i0, i1)], [g[p-j] for j in range(j0, j1)]
        r = [[m[i][j]-(m[i-1][j-1] if i and j else 0)-u[i]*w[j]
              for j in range(e)] for i in range(a)]
        assert not any(any(row[1:]) for row in r[1:])
        branches = [(u, w), ([1]+[0]*(a-1), r[0]),
                    ([0]+[row[0] for row in r[1:]], [1]+[0]*(e-1))]
        # Probe all unit inputs, not just one random vector.
        for j in range(e):
            y = [0]*a
            for left, right in branches:
                b = [right[j-l] if j >= l else 0 for l in range(e)]
                for i in range(a):
                    y[i] += sum(left[i-l]*b[l] for l in range(min(i+1, e)))
            assert y == [row[j] for row in m]
        counts["Toeplitz rectangles"] += 1


def shear():
    def mul(A, B):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]

    diag = lambda a, b: [[a, 0], [0, b]]
    H = [[1, 1], [1, -1]]
    # S (2C) S = (1+i)H in Gaussian integers, by real/imaginary parts.
    C2 = [[(1, 1), (1, -1)], [(1, -1), (1, 1)]]
    for i, j in product(range(2), repeat=2):
        x, y = C2[i][j]
        for _ in range(i+j):
            x, y = -y, x
        assert x == y == H[i][j]
    K = mul(mul(mul(mul(H, diag(2, 1)), H), diag(-3, 1)), H)
    assert K == [[-8, -10], [0, -6]]

    def word(t):
        assert t
        d = 4*t/5
        return mul(mul(diag(-d/8, F(-1, 6)), K), diag(1/d, 1))

    for k in range(-32, 33):
        mu = F(k, 7)
        t = 1+mu**2
        assert mul(word(t), word(mu-t)) == [[1, mu], [0, 1]]
        counts["rational shears"] += 1


def patterns(r):
    if not r:
        yield ()
    for width in (1, 2):
        if r >= width:
            for tail in patterns(r-width):
                yield (width,)+tail


def packing(radices):
    # Enumerate all compositions into pairs and singletons. Zigzag orders
    # exercise nonconsecutive pairs. Compare the address rule to nested loops.
    for blocks in product(*(patterns(r) for r in radices)):
        axes = []
        for r, sizes in zip(radices, blocks):
            digits = sorted(range(r), key=lambda d: (d % 2, d))
            axes.append([digits[sum(sizes[:j]):sum(sizes[:j+1])] for j in range(len(sizes))])
        actual = {}
        expected = []
        for choices in product(*(range(len(b)) for b in blocks)):
            sector = [axis[j] for axis, j in zip(axes, choices)]
            for point in product(*sector):
                S, Q, offset, I = 0, 1, 0, 0
                for j, (r, a, block, chosen) in enumerate(zip(radices, point, sector, choices)):
                    q, p = len(block), sum(blocks[j][:chosen])
                    S += Q*p*prod(radices[j+1:])
                    Q *= q
                    offset = offset*q+block.index(a)
                    I = I*r+a
                assert S+offset == len(expected)
                assert Q == 1 << sum(len(b) == 2 for b in sector)
                expected.append(point)
                actual[I] = S+offset
        assert sorted(actual.values()) == list(range(prod(radices)))
        for i, point in enumerate(product(*(range(r) for r in radices))):
            assert expected[actual[i]] == point
        counts["packing grids"] += 1
        counts["packed addresses"] += len(expected)


def lengths(n):
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    L, factors = 1, []
    for r in primes:
        if L*r > 2*n:
            break
        L *= r
        factors.append(r)
    else:
        raise AssertionError("prime prefix too short for this sample")
    q = 1
    while L < 2*n:
        L *= 2
        q *= 2
    assert 2*n <= L < 4*n and q < 2*r
    if q > 1:
        factors.append(q)
    D = 2*n*L*(1 << (16*L-1).bit_length())
    assert D < 64*n*L**2 < 1024*n**3
    assert D % L == D % (2*n) == D % 4 == 0
    assert all(D % (1 << j) == 0 for j in range((8*L).bit_length()))
    counts["working lengths"] += 1
    if n > 48:
        return
    # Phase equality is equality of integer exponents modulo the order.
    powers = [pow(L//r, -1, r) for r in factors]
    residues = [sum((L//r)*d*(j % r) for r, d in zip(factors, powers)) % L for j in range(L)]
    assert residues == list(range(L))
    for j, k in product(range(L), repeat=2):
        exp = sum((L//r)*d*(j % r)*(k % r) for r, d in zip(factors, powers))
        assert (exp-j*k) % L == 0
        counts["CRT exponents"] += 1
    for P in (L, 2*n-1):
        kernel = {h % P: -h*h for h in range(1-n, n)}
        assert len(kernel) == 2*n-1
        for j, k in product(range(n), repeat=2):
            assert (j*j+kernel[(k-j) % P]+k*k-2*j*k) % (2*n) == 0
            assert (j+k) % (2*n-1) == j+k
            counts["chirp exponents"] += 1


if __name__ == "__main__":
    constants()
    for h in range(4, 8):
        scalar_network(h)
    for m in range(1, 7):
        frames(m)
    replay()
    for r in range(1, 17):
        newton(r)
    for v in range(2, 12):
        toeplitz(v)
    shear()
    for ell in range(1, 4):
        for shape in product(range(2, 5), repeat=ell):
            packing(shape)
    for n in range(1, 8193):
        lengths(n)
    for a, b in product(range(1, 9), repeat=2):
        for i, j, k, l in product(range(a), range(b), range(a), range(b)):
            assert ((b*i+j)*(k+a*l)-b*i*k-a*j*l-j*k) % (a*b) == 0
            counts["mixed-radix exponents"] += 1
    print(dict(counts))


"""第 330 篇，有限恒等式与数值归一化核对。仅用标准库，不检验无零点定理或渐近阈值。"""
from cmath import exp, pi
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, gcd, isqrt, prod


def e(x):
    return exp(2j * pi * float(x % 1))


def close(x, y):
    assert abs(x - y) < 5e-10 * max(1, abs(x), abs(y)), (x, y)


def prime(t):
    return t >= 2 and all(t % j for j in range(2, isqrt(t) + 1))


def phi(n):
    return sum(gcd(n, x) == 1 for x in range(n))


def T(l, m):
    return 1 + l * (m - 1)


def F(l, m, d):
    # 对 x^2-1 和 (x-1)^2 均取根 1。其重数 d 分别为 1 和 2。
    return (2 * (m - 1) + l * (m - 1)**2) if d == 1 else (m - 1)**2


def derivative(l, m, d):
    return 2 * (T(l, m) if d == 1 else m - 1)


def valuation(a, p):
    assert a
    s = 0
    while not a % p:
        s += 1
        a //= p
    return s


def auxiliary():
    shifts = pr = zero = counts = lifts = fibers = 0
    for d, l, D in product((1, 2), range(1, 10), range(1, 13)):
        i = D - 1
        for m in range(1, 26):
            x = D*m - i
            a = T(l*D, m)
            b = F(l*D, m, d)
            assert x >= 1 and T(l, x) == a
            assert (l*D)**d * b == ((a*a - 1) if d == 1 else (a - 1)**2)
            assert F(l, x, d) == D**d * b
            shifts += 1
            pr += prime(a)
            zero += b == 0
        assert sum(gcd(T(l, m), D) == 1 for m in range(D)) * phi(l) == phi(l*D)
        counts += 1
        for p in (3, 5, 7, 11):
            if D % p:
                def freq(a):
                    return Counter(F(a, x, d) % p for x in range(p)
                                   if T(a, x) % p and derivative(a, x, d) % p)
                old, new = freq(l), freq(l*D)
                for y in range(p):
                    assert new[y] == old[D**d * y % p]
                    fibers += 1
    for d, l, p in product((1, 2), range(1, 8), (2, 3, 5, 7)):
        for x in range(1, 2*p+1):
            if T(l, x) % p == 0 or not derivative(l, x, d):
                continue
            s = valuation(derivative(l, x, d), p)
            E = 2*s + 1
            for j in range(E + 1, E + 3):
                a = p**(E-s)
                classes = range(x % a, p**j, a)
                assert all(T(l, z) % p for z in classes)
                values = Counter(F(l, z, d) % p**j for z in classes)
                assert values == {y: p**s for y in range(F(l, x, d) % p**E, p**j, p**E)}
                lifts += 1
    # 单独检验允许 h(p)=0 的情形，h=(x-2)(x-1)，p=2。
    h = lambda t: (t-2)*(t-1)
    assert prime(2) and h(2) == 0 and h(3) > 0
    return shifts, pr, zero, counts, fibers, lifts


def vaughan():
    # 素数对数按独立形式基向量处理，对每个基向量分别检查卷积。
    N = 105
    points = range(1, N+1)
    primes = [x for x in points if prime(x)]
    def divisors(n):
        return [d for d in range(1, n+1) if not n % d]
    ds = {x: divisors(x) for x in points}
    mu = [0] + [prod(-1 if x % (p*p) else 0 for p in primes if x % p == 0)
                for x in points]
    def conv(a, b):
        return [0] + [sum(a[t] * b[x//t] for t in ds[x]) for x in points]
    one = [0] + [1]*N
    assert conv(mu, one) == [0, 1]+[0]*(N-1)
    checks = bounds = 0
    for p in primes:
        # 用 p 在 n 中的指数作为 log n 的第 p 个坐标。
        logs = [0] + [valuation(x, p) for x in points]
        lam = [0] + [int(x > 1 and x == p**logs[x]) for x in points]
        assert conv(one, lam) == logs
        for z in (1, 2, 5, 14, N):
            def low(a):
                return a[:z+1] + [0]*(N-z)
            def high(a):
                return [0]*(z+1)+a[z+1:]
            a = conv(low(mu), logs)
            b = conv(conv(low(mu), low(lam)), one)
            c = conv(conv(high(mu), one), high(lam))
            assert [x+y-w+t for x, y, w, t in zip(low(lam), a, b, c)] == lam
            checks += N
        # 有限差商夹逼，在既约及非既约类上均核对非负性所给的不等式。
        for b in (3, 4, 5):
            for r in range(b):
                for x, h in ((15, 3), (56, 11), (90, 8), (Q(41, 2), Q(3, 2))):
                    def smooth(v):
                        return sum((v-t)*lam[t] for t in points if t % b == r and t <= v)
                    total = sum(lam[t] for t in points if t % b == r and t <= x)
                    assert smooth(x) - smooth(x-h) <= h*total <= smooth(x+h)-smooth(x)
                    bounds += 1
    return checks, bounds


def difference():
    # 在乘积截断下枚举带正负位移的全部平移顶点。
    count = linear = clipped = 0
    A, B = 4, 5
    for k in (2, 3, 4):
        def f(x):
            return 7*x**k - 4*x**(k-1) + 9*x - 4
        def cube(arr):
            return [(sum(x for b, x in zip(v, arr) if b), (-1)**(len(arr)-sum(v)))
                    for v in product((0, 1), repeat=len(arr))]
        for us in product((-1, 0, 1), repeat=k):
            for vs in product((-1, 0, 1), repeat=k-1):
                if not all(us + vs) and (us.count(0) + vs.count(0)) > 1:
                    continue
                h, v = cube(us), cube(vs)
                for n in range(B, 2*B):
                    section = [m for m in range(A, 2*A)
                               if all(A <= m+t < 2*A and B <= n+y < 2*B and
                                      22 <= (m+t)*(n+y) <= 51 for t, _ in v for y, _ in h)]
                    count += 1
                    if not section:
                        continue
                    assert section == list(range(section[0], section[-1]+1))
                    clipped += len(section) < A
                    def mixed(m):
                        return sum(a*b*f((m+t)*(n+y)) for t, a in v for y, b in h)
                    for m in section:
                        assert mixed(m+1) - mixed(m) == factorial(k)**2 * 7 * prod(us + vs)
                        linear += 1
    return count, clipped, linear


def local():
    # 以与纤维大小不同的目标权重检查 (6.19)，包括相对于 T_l 的单位约束。
    count = 0
    for l, p, d in product((1, 3, 5, 6), (3, 5, 7), (1, 2)):
        chosen = {F(l, x, d) % p: x for x in range(p)
                  if T(l, x) % p and derivative(l, x, d) % p}
        assert chosen
        den = sum(y+1 for y in chosen)
        np = sum(T(l, x) % p != 0 for x in range(p))
        psi = {x: Q(np*(y+1), den) for y, x in chosen.items()}
        assert sum(psi.values()) == np
        for j in (1, 2):
            m = p**j
            units = [x for x in range(m) if T(l, x) % p]
            assert len(units) == np * (m//p)
            roots = [e(Q(i, m)) for i in range(m)]
            for v in range(1, m):
                if v % p == 0:
                    continue
                z = [roots[v * F(l, x, d) % m] for x in units]
                a = sum(z)/len(z)
                b = sum((psi.get(x % p, 0)-1)*y for x, y in zip(units, z))/len(z)
                target = sum(Q(y+1, den)*roots[v*y % p] for y in chosen) if j == 1 else 0
                close(a + b, target)
                count += 1
    return count


def ordered():
    # 以实有序区间和复值输入直接核对 (6.5)、配对变换及符号。
    n = 41
    x1 = range(1, 15)
    x2 = range(19, n+1)
    signs = 0
    for D, H in ((3, 5), (4, 7), (6, 9)):
        points = [Q(0)]
        for q in range(2, H+1):
            if gcd(q, D) == 1 and all(q % (i*i) for i in range(2, isqrt(q)+1)):
                points.extend(Q(j, q) for j in range(1, q) if gcd(j, q) == 1)
        coeff = {t: (2*e(3*t) + e(t))/3 for t in points}
        assert len({(t-Q(j, D)) % 1 for t in points for j in range(D)}) == D*len(points)
        for r in range(D):
            f = {x: complex(3-x % 6, x % 4-2)/6 for x in x1 if x % D == 0}
            g = {x: complex(1-x % 5, 4-x % 8)/7 for x in x2 if x % D == r}
            k = {x: D/n*sum(coeff[t]*e(-t*x) for t in points)
                 for x in range(1, n+1) if x % D == r}
            def hat(a, s):
                return sum(w*e(-s*x) for x, w in a.items())
            direct = sum(k[y-x]*f[x]*g[y] for x, y in product(f, g))/n
            close(direct, D*sum(coeff[t]*hat(f, -t)*hat(g, t) for t in points)/n**2)
            for m in (2*n+1, 3*n):
                grid = [Q(j, m) for j in range(m)]
                close(direct, sum(hat(k, -t)*hat(f, -t)*hat(g, t) for t in grid)/(n*m))
                signs += 1
    return signs


def powers():
    count = 0
    for k, d, ratio in product(range(2, 31), (6, 216, 10**40), (1, 2, 1000)):
        eta = Q(1, 10000*k)
        gamma = Q(1, 1000*k*2**k)
        # 代入多个满足范围限制的正参数，不声称已建立相应的小弧定理。
        cm = Q(1, 5*ratio*k**2)
        nu = min(eta, cm/k)/10
        beta = zeta = nu/100
        tau = beta*gamma/(1000*k*(d+1))
        sigma = gamma*tau/4
        assert 0 < cm < Q(1, 4) and zeta - cm/k < -nu
        assert 6*beta + tau < 1 and (d-2)*tau < beta/2
        assert max(2*beta-eta, 5*beta/2-nu) < -beta*gamma/4
        assert max(2*eta+4*beta+zeta-Q(1, 32*k), 2*beta+k*zeta-1,
                   2*beta+eta-1, eta+7*beta/2-1) < -beta*gamma/4
        assert beta*gamma/4 > (3*d+2)*tau + sigma
        assert k*tau < Q(1, 2) and beta*gamma/2 - tau > sigma
        count += 1
    eps = [Q(1, a**4) for a in (5, 7, 11)] + [Q(0)]
    for vec in product((Q(0), Q(-3, 4), Q(1, 2)), repeat=4):
        diff = prod(vec) - prod(a-b for a, b in zip(vec, eps))
        assert diff == sum((-1)**(j+1)*prod(eps[i] if i in B else vec[i] for i in range(4))
                           for j in range(1, 5) for B in combinations(range(4), j))
    return count, 3**len(eps)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    print('shifts, prime inputs, zero values, unit counts, fibers, lifts', auxiliary())
    print('Vaughan coefficients, positive differences', vaughan())
    print('sections, nonempty clipped sections, linear phases', difference())
    print('weighted unit multipliers', local())
    print('ordered pair sign checks', ordered())
    print('exponent cases, signed expansions', powers())

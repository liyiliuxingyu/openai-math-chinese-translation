"""第 331 篇的独立有限算例。只核对列出的恒等式和常数，不验证一般性定理。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, gcd, isqrt, prod


def directed_squares():
    # §2. 按差平方的两种方向分别计数，枚举三点上的所有容许有向图。
    graphs = 0
    for p in (3, 5, 7, 11, 13, 17):
        squares = {x*x % p for x in range(1, p)}
        assert len(squares)*2 == p-1
        # Gauss 和的模方。统计各相位的重数，非零相位重数相同，利用单位根之和为零。
        for k in range(1, p):
            c = Counter(k*(x*x-y*y) % p for x in range(p) for y in range(p))
            assert c[0] == 2*p-1 and all(c[i] == p-1 for i in range(1, p))
        for signs in product((-1, 0, 1), repeat=3):
            pairs = list(zip(signs, combinations(range(3), 2)))
            m = sum(s != 0 for s in signs)
            v = sum(all(not s or s*(z[j]-z[i]) % p in squares
                        for s, (i, j) in pairs) for z in product(range(p), repeat=3))
            # 2p |v/p³-2^(-m)| <= m(1+sqrt(p))，有理数比较。
            t = max(0, 2*p*abs(F(v, p**3)-F(1, 2**m))-m)
            assert t*t <= p*m*m
            graphs += 1
    return graphs


def square_lifts():
    # §6. 以重数核对指定根和二进单位的推前分布。
    odd = two = 0
    for p in (3, 5, 7, 11, 13):
        for j in (1, 2, 3, 4):
            q = p**j
            for c in range(1, p):
                counts = Counter(m*m % q for m in range(c, q, p))
                assert counts == Counter(range(c*c % p, q, p))
                odd += 1
    for j in range(1, 13):
        q = 2**j
        counts = Counter(m*m % q for m in range(1, q, 2))
        assert counts == ({1: q//2} if j < 3 else {a: 4 for a in range(1, q, 8)})
        two += 1
    sieve = 0
    for q in (1, 3, 5, 7, 9, 15, 21, 25, 27, 35, 45, 63, 105, 315):
        primes = [p for p in (3, 5, 7) if q % p == 0]
        phi = sum(gcd(q, i) == 1 for i in range(q))
        for m in range(q):
            w = [F(p*int(m % p == 0)-1, p-1) for p in primes]
            lhs = sum((-1)**k * prod(v) for k in range(len(w)+1)
                      for v in combinations(w, k))
            assert lhs == F(q, phi)*int(gcd(m, q) == 1)
            sieve += 1
    return odd, two, sieve


def directed_bilinear_form():
    # §6. 将 Fourier 变量取模 101。所有相位的整数绝对值均 < 101，
    # 因而只需比较常数项。这也检验了 F 与 J 的先后及两个 Fourier 符号。
    n, q = 27, 101
    f = {x: (-1)**x*(x+2) for x in range(1, 10)}
    g = {y: (y % 5)-3 for y in range(11, n+1)}
    h = {m*m: (-1)**m*2*m for m in range(1, isqrt(n)+1)}
    phases = Counter()
    for x, y, r in product(f, g, h):
        assert abs(r+x-y) < q
        phases[(r+x-y) % q] += h[r]*f[x]*g[y]
    direct = sum(f[x]*h[r]*g.get(x+r, 0) for x, r in product(f, h))
    assert phases[0] == direct != 0
    assert sum(f[x]*h[r]*g.get(x-r, 0) for x, r in product(f, h)) == 0
    return direct


def progression_fibers():
    # §7. 用差非平方的集合，逐项核对倍数、补零及负号。
    # 这里仅检查有限代数恒等式，无须尺度阈值。
    fibers = frequencies = 0
    for d in (8, 24, 40):
        n = 4*d*d+13
        length = (n+d*d-1)//(d*d)
        lam = F(d*d*length, n)
        assert 1 <= lam < 1+F(d*d, n)
        squares = {i*i for i in range(1, isqrt(n)+1)}
        selected = set()
        for t in range(1, n+1):
            if not any(t-x in selected for x in squares if x < t):
                selected.add(t)
        for a in range(d):
            indices = [j for j in range(1, d*d+1) if j % d == a]
            assert len(indices) == d
            old = {x for x in selected if x % d == a}
            lifted = []
            for j in indices:
                c = j-d*d
                new = [y for y in range(1, length+1) if d*d*y+c in selected]
                assert all(y-x not in squares for x, y in combinations(new, 2))
                lifted.extend((y, c) for y in new)
            assert Counter(d*d*y+c for y, c in lifted) == Counter(old)
            fibers += 1
            for q in (1, 7, 11, 77):
                for k in range(q):
                    if gcd(k, q) != 1:
                        continue
                    # 比较每个单位根前的系数，包含 q=1 的零频率。
                    first = Counter(-k*x % q for x in old)
                    b = d*d*k % q
                    assert gcd(b, q) == 1
                    second = Counter((-k*c-b*y) % q for y, c in lifted)
                    assert first == second and lam/(d*length) == F(d, n)
                    frequencies += 1
    return fibers, frequencies


def admissible_cycles():
    # §8. 各局部构造及其在模 8*3*5*7 的合并，检查环回边。
    increments = {8: [1]*24}
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        squares = {x*x % p for x in range(1, p)}
        if p-1 in squares:
            row = [1, p-1]*12
        else:
            a, b = next((x, y) for x, y in product(sorted(squares), repeat=2) if (x+y+1) % p == 0)
            row = [a, b, 1]*8
        assert set(row) <= squares and sum(row) % p == 0 and len(row) == 24
        increments[p] = row
    bases = (8, 3, 5, 7)
    mod = prod(bases)
    deltas = [next(r for r in range(mod) if all(
              r % p == increments[p][j] for p in bases)) for j in range(24)]
    units = {x*x % mod for x in range(mod) if gcd(x, mod) == 1}
    for x in range(mod):
        a = x
        for u in deltas:
            b = (a+u) % mod
            assert (b-a) % mod in units
            a = b
        assert a == x
    return len(increments), mod, len(deltas)*mod


def exponents():
    # §§7–9. d 虽极大，涉及的指数不等式仍可用有理数精确核对。
    d = factorial(24)**161
    beta, gamma = F(1, 10**5), F(1, 64)
    tau = beta*gamma/(1000*(d+1))
    sigma = gamma*tau/4
    assert d*tau < beta*gamma/1000 < beta/2
    assert 3*beta*gamma/8-tau >= sigma > 0
    assert 1-tau > 6*beta and 2*tau < F(1, 2)
    assert 23*tau == 5888*sigma and gamma*tau == 4*sigma
    assert beta/6-(3*d+2)*tau > beta*(F(1, 6)-F(3, 64000)) > beta/7 > 2*sigma
    # §9. 例外质量的加权和，精确核对有限容斥的每个系数。
    ps = (3, 5, 7, 11, 13)
    all_sets = [s for k in range(1, len(ps)+1) for s in combinations(ps, k)]
    assert sum(F(1, prod(s)**3) for s in all_sets) == prod(1+F(1, p**3) for p in ps)-1 <= F(1, 4)
    for subset in all_sets:
        assert sum((-1)**(len(s)+1) for s in all_sets if set(s) <= set(subset)) == 1
    return len(all_sets)


if __name__ == "__main__":
    print("directed graphs", directed_squares())
    print("odd and dyadic lifts, complete sieve", square_lifts())
    print("ordered form before normalization", directed_bilinear_form())
    print("progression fibers and frequencies", progression_fibers())
    print("local cycles, initial residues, edges", admissible_cycles())
    print("exact exponents and subset checks", exponents())

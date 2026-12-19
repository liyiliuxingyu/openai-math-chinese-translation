"""Finite exact checks for paper 0261. These do not certify the asymptotic bounds."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial, isqrt, prod


def weak(total, places):
    if places == 1:
        yield (total,)
        return
    for head in range(total + 1):
        for rest in weak(total - head, places - 1):
            yield (head,) + rest


def moments():
    tests = 0
    for t, r in product(range(7), range(1, 5)):
        rows = list(weak(t, r))
        for orders in product(range(3), repeat=r):
            h = sum(orders)
            observed = sum(prod(prod(range(x-d+1, x+1))
                                for x, d in zip(row, orders)) for row in rows)
            expected = (prod(range(t-h+1, t+1)) * prod(map(factorial, orders)))
            assert observed * prod(range(r, r+h)) == expected * len(rows)
            tests += 1
    return tests


def vertex():
    tests = 0
    for n in range(2, 6):
        counts = Counter()
        for p, q, r, s in product(range(n), repeat=4):
            pairs = (p == q and r == s, p == r and q == s)
            for a, b in product(range(2), repeat=2):
                if pairs[a] and pairs[b]:
                    counts[a, b] += 1
            tests += 1
        for a, b in product(range(2), repeat=2):
            assert counts[a, b] == (n**2 if a == b else n)
    return tests


def traces():
    # n=2, V then U. In ordinary monomials use factorial squared norms.
    # Compare tr(F*F) and tr((F*F)^2) to the path sums of (19), (21), (22).
    tests = 0
    for a, b in product(range(1, 4), range(3)):
        domain = [v+u for v, u in product(weak(a, 4), weak(b, 4))]
        norms = {m: prod(map(factorial, m)) for m in domain}
        matrix = defaultdict(dict)
        for m in domain:
            for i in (0, 1):
                if m[i]:
                    out = list(m)
                    out[i] -= 1
                    out[4+2*i] += 1
                    matrix[tuple(out)][m] = m[i]
        gram = Counter()
        for row, terms in matrix.items():
            w = prod(map(factorial, row))
            for (m, x), (u, y) in product(terms.items(), repeat=2):
                gram[m, u] += Fraction(w*x*y, norms[m])
        first = sum(gram[m, m] for m in domain)
        second = sum(value * gram[u, m] for (m, u), value in gram.items())
        t1 = t2 = 0
        for m in domain:
            diag = [m[i]*(m[4+2*i]+1) for i in (0, 1)]
            t1 += sum(diag)
            for i, j in product((0, 1), repeat=2):
                t2 += diag[i] * diag[j]  # N,N
                if i != j:  # D,D
                    t2 += m[i]*(m[j]+1)*(m[4+2*i]+1)*m[4+2*j]
        assert (t1, t2) == (first, second)
        tests += 1
    return tests


def paths(n):
    s = isqrt(n)
    s -= (n-s) % 2
    k, m = (n-s)//2, (n+s)//2
    layers = ''.join('V' + 'U'*(1+i*s//k-(i-1)*s//k) for i in range(1, k+1))
    assert 'VV' not in layers and layers.count('V') == k and layers.count('U') == m
    for i in range(n):
        for j in range(i+1, n+1):
            part = layers[i:j]
            d = m*part.count('V') - k*part.count('U')
            assert d <= m+k and (len(part) < n or d == 0)
    vs = [i for i in range(n) if layers[i] == 'V']
    alpha, beta = Fraction(1, 3), Fraction(2, 5)

    @cache
    def weight(word):
        w = sum(x != y for x, y in zip(word, word[1:]))
        dv = sum(word[i] for i in vs)
        value = Fraction(1, n**w) * alpha**(-dv) * beta**(sum(word)-dv)
        for i in vs:
            if not word[i]:
                h = sum(0 <= j < n and not word[j] for j in (i-1, i+1))
                value *= 1 + 1/(alpha*n**h)
        return value

    counts = Counter()
    totals = Counter()
    c = (1+alpha)/n**2
    for word in product((0, 1), repeat=n):
        image = list(word)
        for i in vs:
            if i and word[i-1] == word[i+1] == 1:
                image[i] = 1
        y = tuple(image)
        assert weight(word) == weight(y)*c**(sum(y)-sum(word))
        counts[y] += 1
        totals[y] += weight(word)
    for y, count in counts.items():
        sites = [i for i in vs if i and y[i-1] == y[i+1] == 1]
        assert all(y[i] for i in sites) and count == 2**len(sites)
        assert totals[y] == weight(y)*(1+c)**len(sites)
    weight.cache_clear()
    return sum(counts.values()), len(counts)


def gates():
    for n in range(2, 501):
        t = isqrt(n-1) + 1
        r = (n+t-1)//t
        bound = 2*n**3 + r*n**2 + r*n**(t+1) + n**(r-1) + 1
        assert r <= t and bound <= n**(t+3)
        if n == 2:
            assert bound == 30
    return 499


if __name__ == '__main__':
    print("factorial moments, vertex tuples, trace pairs:", moments(), vertex(), traces())
    print("type words and images:", *map(sum, zip(*(paths(n) for n in range(7, 15)))))
    print("gate bounds:", gates())

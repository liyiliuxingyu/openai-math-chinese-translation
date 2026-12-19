"""Exact finite checks for 0251. Run with python -X utf8 -I -B, without -O."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("enable assertions")

root = Path(__file__).resolve().parents[2]
stats = Counter()


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def add(a, b, c=1):
    return [[x+c*y for x, y in zip(u, v, strict=True)] for u, v in zip(a, b, strict=True)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def mul(a, b):
    assert len(a[0]) == len(b)
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col) if x and y) for col in cols] for row in a]


def block(a, b, c, d):
    return [x+y for x, y in zip(a+c, b+d, strict=True)]


def kron(a, b):
    return [[x*y for x in row for y in line] for row in a for line in b]


def inverse_det(a):
    n = len(a)
    b = [list(map(F, x+y)) for x, y in zip(a, eye(n))]
    det = F(1)
    for i in range(n):
        j = next(j for j in range(i, n) if b[j][i])
        if i != j:
            b[i], b[j] = b[j], b[i]
            det = -det
        p = b[i][i]
        det *= p
        b[i] = [v/p for v in b[i]]
        for j in range(n):
            if j != i and b[j][i]:
                b[j] = [x-b[j][i]*y for x, y in zip(b[j], b[i])]
    return [row[n:] for row in b], det


def sectors():
    for q, b, j in product(range(2, 9), range(2, 6), range(11)):
        width = q**b
        total = mean = 0
        for r in range(j+1):
            copies = comb(j, r)*(width-q)**(j-r)
            mass = F(copies*q**r, width**j)
            p = F(q, width)
            assert mass == comb(j, r)*p**r*(1-p)**(j-r)
            total += mass
            mean += r*mass
            stats["sector weights"] += 1
        assert total == 1 and mean == j*p
    # List all small vacancy profiles meeting the divisibility and load hypotheses.
    for cap, h in product(range(1, 5), range(1, 5)):
        for profile in product(range(cap+1), repeat=6):
            groups, rem = divmod(sum(profile), h)
            if groups <= cap or rem:
                continue
            times = [t for t, slots in enumerate(profile) for _ in range(slots)]
            for j in range(groups):
                assigned = times[j::groups]
                assert len(assigned) == len(set(assigned)) == h
            stats["vacancy profiles"] += 1


def shift_and_boundary():
    for t in range(1, 13):
        for s in (F(-2), F(1, 3), F(4)):
            v = [[comb(j, i)*s**(j-i) if i <= j else 0 for j in range(t)] for i in range(t)]
            minus = [[(-1)**abs(j-i)*v[i][j] for j in range(t)] for i in range(t)]
            assert mul(v, minus) == eye(t)
            for i in range(t):
                for j in range(i, t):
                    assert v[i][j] == s**(j-i)*factorial(j)/(factorial(j-i)*factorial(i))
                    stats["translation entries"] += 1

    # G(z)=[[2,z],[-z,3+z]], J=adj(G), u=6+2z+z^2. G0 and G1 do not commute.
    def tensor_power(f, k):
        result = [[[1]]]
        for _ in range(k):
            z = scale(0, eye(2*len(result[0])))
            out = [z for _ in range(len(result)+1)]
            for i, m in enumerate(result):
                for j, a in enumerate(f):
                    out[i+j] = add(out[i+j], kron(m, a))
            result = out
        return result

    def divide_series(num, den, t):
        c = []
        for i in range(t):
            h = num[i] if i < len(num) else 0
            c.append(F(h-sum(den[j]*c[i-j] for j in range(1, min(i+1, len(den)))), den[0]))
        return c

    for k in (1, 2, 3):
        n = 2**k
        g = tensor_power([[[2, 0], [0, 3]], [[0, 1], [-1, 1]]], k)
        jmat = tensor_power([[[3, 0], [0, 2]], [[1, -1], [1, 0]]], k)
        u = [1]
        for _ in range(k):
            tmp = [0]*(len(u)+2)
            for i, x in enumerate(u):
                for j, y in enumerate([6, 2, 1]):
                    tmp[i+j] += x*y
            u = tmp
        generators = {(i, j): mul(x, y) for i, x in enumerate(jmat) for j, y in enumerate(g)}
        zero = scale(0, eye(n))
        assert generators[0, 1] != mul(g[1], jmat[0])
        for t in (k+1, 3*k, 3*k+2):
            T = t-k
            for mod in ([-1]+[0]*(t-1)+[1], [comb(t, i)*(-1)**(t-i) for i in range(t+1)]):
                # Both admissible. The roots of u have modulus sqrt(6), those of mod modulus 1.
                eta = divide_series(mod, u, t)
                prefix = divide_series(u, mod, T)
                q, rems = [], []
                for m in range(t+k):
                    poly = [int(i == m) for i in range(t+k)]
                    coeff = [0]*k
                    for j in reversed(range(k)):
                        coeff[j] = poly[t+j]
                        for i, x in enumerate(mod):
                            poly[i+j] -= coeff[j]*x
                    assert not any(poly[t:])
                    q.append(coeff)
                    rems.append(poly[:t])
                g0_inv = inverse_det(g[0])[0]
                for b in range(t):
                    # Compute column b of W directly and solve A_G S = W - A_G.
                    s = []
                    for a in range(t):
                        v = zero
                        for j in range(k+1):
                            v = add(v, g[j], rems[b+j][a]-int(b+j == a))
                        for j in range(1, min(k, a)+1):
                            v = add(v, mul(g[j], s[a-j]), -1)
                        s.append(mul(g0_inv, v))
                    for a in range(t):
                        value = s[a]
                        if a < T:
                            value = zero
                            for i in range(a+1):
                                value = add(value, s[a-i], prefix[i])
                        expected = zero
                        for (i, j), gen in generators.items():
                            if a < T:
                                gamma = -q[b+j][a-i] if 0 <= a-i < k else 0
                            else:
                                gamma = -sum(eta[a-i-h]*q[b+j][h] for h in range(k) if a-i-h >= 0)
                            if gamma:
                                expected = add(expected, gen, gamma)
                        assert expected == value
                        if b < T or 2*k <= a < T:
                            assert value == zero
                        stats["boundary blocks"] += 1


def exchange_table():
    # Read both printed tables as simple sums of a,b,c,d. Do not evaluate TeX as code.
    tables = []
    for folder in ("original/0251/build", "translated/0251"):
        s = (root / folder / "sections/07-pivots.tex").read_text(encoding="utf8")
        body = s.split(r"\midrule")[1].split(r"\bottomrule")[0].replace("$", "")
        rows = [[x.strip() for x in r.split("&")] for r in body.split(r"\\") if r.strip()]
        assert [r[0] for r in rows] == list("0123456") and all(len(r) == 5 for r in rows)
        tables.append(rows)
    assert tables[0] == tables[1]
    for lam in [F(i, j) for j in (1, 2, 5) for i in range(-7, 8) if i not in (0, j)]:
        def unit(form):
            v = [0]*4
            for term in form.split("+"):
                if term == r"\lambda a":
                    v[0] += lam
                else:
                    assert term in list("abcd")
                    v["abcd".index(term)] += 1
            return v

        def basis(text):
            assert text.startswith("(") and text.endswith(")")
            return [unit(x) for x in text[1:-1].split(",")]

        def determinant(text):
            return {"1": 1, r"1-\lambda": 1-lam}[text]

        x = basis(r"(a+b,b+c,c+d,d+\lambda a)")
        y = eye(4)
        for stage, ys, xs, dy, dx in tables[0]:
            if stage in "1346":
                i = 1 if stage in "13" else 3
                x[i], y[i] = y[i], x[i]
            if stage in "25":
                i = 0 if stage == "2" else 2
                y[i] = [r+s for r, s in zip(y[i], y[i+1])]
            assert y == basis(ys)
            assert x == basis({"X": r"(a+b,b+c,c+d,d+\lambda a)",
                               "X_b": r"(a+b,b,c+d,d+\lambda a)",
                               "X_d": r"(a+b,b+c,c+d,d)"}[xs])
            assert determinant(dy) == inverse_det(y)[1]
            assert determinant(dx) == inverse_det(x)[1]
            stats["table determinants"] += 2
        x = [x[i] for i in (1, 0, 3, 2)]
        y = [y[i] for i in (0, 1, 3, 2)]
        T = mul(x, inverse_det(y)[0])
        delta = [-1, 1, lam, -lam]
        signs = [1, -1, 1, -1]
        assert T == add(eye(4), mul(transpose([delta]), [signs]), 1/(1-lam))
        u = 1/lam
        b = [[1, 1], [1, u]]
        square = kron(b, b)
        for i, a in enumerate((2, 1, 3, 0)):
            for j, c in enumerate((1, 2, 3, 0)):
                left = (1-lam)/delta[i]*(u if i < 3 else 1)
                right = signs[j]*(lam if j == 3 else 1)
                assert left*T[i][j]*right == square[a][c]
                stats["rescaled entries"] += 1


def feedback_cells():
    # Check the two rational identities in the reflection argument, including signs.
    a = [[2, -1, 0], [-1, 0, 2], [0, 2, 1]]
    ident = eye(3)
    for eps, t in product((F(1, 5), F(2, 7), F(-1, 3)), map(F, (-3, -1, 1, 2))):
        factors = [[[2, 0, 0], [0, 0, 0], [0, 0, 1]],
                   [[0, -1, 0], [-1, 0, 0], [0, 0, 0]],
                   [[0, 0, 0], [0, 0, 2], [0, 2, 0]]]
        k = ident
        first = scale(0, ident)
        for factor in factors:
            k = mul(k, add(ident, factor, eps))
            first = add(first, factor)
        assert first == a
        q = scale(1/eps, add(k, ident, -1))
        m, s, v = (eps-t)/(eps+t), t/(eps+t), 2*eps*t/(eps+t)**2
        cplus, cminus = add(ident, q, t), add(ident, q, -t)
        assert m*s-v == -s != 0 and m
        denominator = add(ident, k, -s)
        assert denominator == scale(eps/(eps+t), cminus)
        assert add(scale(m, ident), k, v-m*s) == scale(eps/(eps+t), cplus)
        direct = add(scale(m, ident), mul(k, inverse_det(denominator)[0]), v)
        assert direct == mul(cplus, inverse_det(cminus)[0]) and inverse_det(direct)[1]
        stats["feedback cells"] += 1


def signed_operators():
    # Explicit recursion and conjugations. Matrices remain small in these examples.
    C, X, Z = [[0, 0], [1, 0]], [[0, 1], [1, 0]], [[1, 0], [0, -1]]
    dmat = [[0]]
    J = X
    for d in range(1, 6):
        I = eye(2**d)
        dmat = add(kron(C, eye(2**(d-1))), kron(Z, dmat))
        assert mul(dmat, dmat) == scale(0, I)
        gamma = add(kron(X, I), kron(Z, dmat))
        n = len(gamma)
        assert mul(gamma, gamma) == eye(n)
        J = kron(J, X if d % 2 == 0 else mul(Z, X))
        assert mul(J, gamma) == mul(transpose(gamma), J)
        assert transpose(J) == scale((-1)**(d*(d+1)//2), J)
        P = scale(0, eye(n))
        for b in range(n//2):
            power = eye(2)
            for _ in range(b.bit_count()):
                power = mul(power, mul(Z, X))
            for i, j in product(range(2), repeat=2):
                P[(n//2)*i+b][(n//2)*j+b] = power[i][j]
        assert mul(mul(P, kron(X, I)), gamma) == mul(kron(eye(2), add(I, dmat)), P)
        assert 2*sum(bool(x) for row in gamma for x in row) == (d+2)*n
        stats["signed recursions"] += 1

        if d > 3:
            continue
        w = n*n
        L = add(kron(gamma, eye(n)), kron(eye(n), gamma), -1)
        A = mul(kron(J, J), L)
        assert A == transpose(A)
        assert sum(bool(x) for row in A for x in row) == (d+2)*w
        pairs = sum(bool(x) for i, row in enumerate(A) for x in row[i+1:])
        assert 2*pairs <= (d+2)*w
        M = kron(gamma, gamma)
        assert mul(kron(gamma, eye(n)), L) == add(eye(w), M, -1)
        order = sorted(range(w), key=lambda x: (x//n).bit_count() % 2)
        r = w//2
        B = [[M[i][j] for j in order[r:]] for i in order[:r]]
        Bi = [[M[i][j] for j in order[:r]] for i in order[r:]]
        assert mul(B, Bi) == eye(r)
        assert all(M[i][j] == 0 for part in (order[:r], order[r:]) for i in part for j in part)
        stats["involution widths"] += w
        if d <= 2:
            # Build R from the projection and solve for the pivot using its off-diagonal blocks.
            G = B+eye(r)
            Q = mul(transpose(G), G)
            R = add(scale(2, mul(mul(G, inverse_det(Q)[0]), transpose(G))), eye(w), -1)
            assert R == transpose(R) and mul(R, R) == eye(w)
            a, c = [v[r:] for v in R[:r]], [v[:r] for v in R[:r]]
            b, e = [v[r:] for v in R[r:]], [v[:r] for v in R[r:]]
            inv = inverse_det(e)[0]
            V = block(scale(-1, mul(inv, b)), inv, add(a, mul(c, mul(inv, b)), -1), mul(c, inv))
            W = block(eye(r), eye(r), eye(r), scale(-1, eye(r)))
            zero = scale(0, eye(r))
            assert mul(W, V) == mul(block(B, zero, zero, scale(-1, transpose(Bi))), W)
            stats["reflection entries"] += w*w
    for d in range(1, 257):
        assert (d-4 > F(3*d, 4)+F(7, 2)) == (d > 30)


if __name__ == "__main__":
    for check in (sectors, shift_and_boundary, exchange_table, feedback_cells, signed_operators):
        check()
        print(check.__name__, dict(stats), flush=True)
        stats.clear()


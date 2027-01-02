"""Exact finite checks for XVIII. They do not verify the global assertions or the BSD input."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod

if not __debug__:
    raise SystemExit("Run without -O")


def add(*ps):
    return [sum(p[j] for p in ps if j < len(p)) for j in range(max(map(len, ps)))]


def mul(a, b):
    out = [0] * (len(a)+len(b)-1)
    for j, c in enumerate(a):
        for k, d in enumerate(b):
            out[j+k] += c*d
    return out


def derivative(p):
    return [i*p[i] for i in range(1, len(p))] or [0]


def moments(p, moment):
    return sum(a * moment(i) for i, a in enumerate(p))


def characters():
    # Sections 3-4. In x=2 cos(theta), normalized Haar moments are Catalan.
    def haar(j):
        return 0 if j % 2 else Q(comb(j, j//2), j//2+1)

    def dx(j):
        return Q(1, j+1)

    sym, leg = [[1], [0, 1]], []
    for n in range(2, 13):
        sym.append(add([0]+sym[-1], [-c for c in sym[-2]]))
    for n in range(13):
        w = list(range(-n, n+1, 2))
        assert w == [-h for h in reversed(w)] and sum(w) == 0
        # Exact formal exponents of the determinant and epsilon twist.
        for dim, cond, conductor in product(range(1, 5), range(4), range(-2, 3)):
            assert sum(h*dim for h in w) == sum(h*(cond+dim*conductor) for h in w) == 0
        assert moments(sym[n], lambda j: 2**j) == n+1
        # (4-x^2)F''-3xF'+n(n+2)F=0 in the trace coordinate.
        f = sym[n]
        df = derivative(f)
        assert not any(add(mul([4, 0, -1], derivative(df)), mul([0, -3], df),
                           mul([n*(n+2)], f)))
        # Shifted P_n(2t-1), before the square-root normalization.
        leg.append([(-1)**(n-j)*comb(n, j)*comb(n+j, j) for j in range(n+1)])
        assert sum(leg[n]) == 1
    for n, k in product(range(13), repeat=2):
        assert moments(mul(sym[n], sym[k]), haar) == int(n == k)
        d = mul(derivative(sym[n]), derivative(sym[k]))
        assert moments(mul([4, 0, -1], d), haar) == (n*(n+2) if n == k else 0)
        assert moments(mul(leg[n], leg[k]), dx) == (Q(1, 2*n+1) if n == k else 0)
    print("3-4  weight sums, 169 character, derivative and shifted Legendre inner products each")


def interpolation():
    # Section 5. Construct B_n and B_n(1-X) independently as coefficient arrays.
    for n in range(1, 13):
        m = 2*n-1
        pol = [0]*(m+1)
        ref = [0]*(m+1)
        for j in range(n, m+1):
            for i in range(m-j+1):
                pol[j+i] += comb(m, j)*comb(m-j, i)*(-1)**i
            for i in range(j+1):
                ref[m-j+i] += comb(m, j)*comb(j, i)*(-1)**i
        assert add(pol, ref) == [1]+[0]*m
        assert not any(pol[:n]) and pol[n] == comb(m, n)
    # Use the lower Taylor bound for exp(20) in 3 sum_{j>=1} exp(-20j).
    e20lo = sum(Q(20**i, factorial(i)) for i in range(21))
    assert 3/(e20lo-1) < Q(1, 10**7)
    # With a simple conjugate pair and a stationary branch, the ratio has
    # coefficients (0,a^2 u^2,0,1) in degrees -3..0. Terms of higher order
    # in the exponential cannot affect these coefficients.
    for u, a in product([Q(-2, 5), 0, Q(3, 7)], [1, 2, 5]):
        ratio = [0, (u*a)**2, 0, 1]
        for power in (2, 3, 4):
            exp_poly = add([1], [0]*power+[u], [0]*(2*power)+[Q(1, 2)*u*u])
            new = mul(ratio, exp_poly)[:4]
            assert new[:3] == ratio[:3]
            assert new[3] == 1+(u**3*a*a if power == 2 else 0)
    print("1, 5  Hermite polynomials n=1..12, tail < 1/10^7, 27 Laurent comparisons")


def boundaries():
    # Sections 2, 7. The overlap point has coordinates (1+i)/2,(1-i)/2.
    # All complex scalars in this function are exactly representable dyadics.
    a, b = (1+1j)/2, (1-1j)/2
    assert (1j*b, -1j*a) == (a, b)
    x, y = b, -a
    assert x*y == -0.5
    start, end = (0, 1/x), (-1/y, 0)
    for c, d in (start, end):
        assert x*d-y*c == 1
    double = -1/(x*y)
    assert tuple(t-s for s, t in zip(start, end)) == (double*x, double*y)
    assert double == 2 and -double/2 == -1
    # Nonzero angular cells. Dualize the negative member, which has
    # jumps (d,c), weight -m. The new positive member still has weight m.
    cases = 0
    for c, d, m in product(range(-3, 4), repeat=3):
        assert int(c <= 0) + int(1-c <= 0) == 1
        if (c-d, m) <= (0, 0):
            continue
        cases += 1
        neg = (d, c, -m)
        dual = (1-neg[0], 1-neg[1], -neg[2])
        assert (dual[0]-dual[1], dual[2]) == (c-d, m)
        assert (1-dual[1], 1-dual[0], dual[2]) == (c, d, m)
    assert cases == 168
    for c, parity, t in product(range(-4, 5), range(2), range(-7, 8)):
        j = (-1)**(c+parity)
        assert (-1)**(1-c+parity) == -j
        assert (c+t <= 0 and j*(-1)**t == 1) == (c+t+parity in range(0, -20, -2))
    print("2, 7  seam unit 1, Cech unit 2, traces -1 and -1/2, 168 pairs, 270 sign tests")


def cup_and_factors():
    # Sections 8-10. The column from the first to last layer of [x,y]
    # is (-b_x)a_y - (-b_y)a_x. Compare seam restriction and trace.
    for ax, ay, bx, by in product(range(-2, 3), repeat=4):
        cup = by*ax-bx*ay
        link = (-bx)*ay-(-by)*ax
        assert link == cup
        restriction = -link
        assert -restriction == cup
        assert -((-by)*ax-(-bx)*ay) == cup
    for t, s in product(range(-4, 5), repeat=2):
        residues = [t, s, -t-s]
        assert sum(-r for r in residues) == 0
    # Local Kummer block F=diag(1,1/p), N e_1=e_2. On the quotient Q,
    # F acts by 1 and the only loss in ker N is the first line.
    for p in [2, 3, 5, 7, 11]:
        for z in range(-3, 4):
            w = Q(1, p)**z
            # Compare inverse factors before division, including both poles.
            full_denom = 1-w/p
            graded_denom = 1-(1+Q(1, p))*w+w*w/p
            assert full_denom*(1-w) == graded_denom
            assert (full_denom == 0) == (z == -1)
            assert (graded_denom == 0) == (z in (0, -1))
            if graded_denom:
                raw = 1/full_denom
                product_of_pieces = 1/graded_denom
                assert raw/product_of_pieces == 1-w
            assert 1-w == -w*(1-1/w)
            assert Q(1, p) * w == Q(1, p)**(1+z)
    # The real defect has sole support at 0. Use R as the symbol 2*pi,
    # and l_p,l_q as formal symbols for the first derivatives at z=0.
    for t in range(-10, 11):
        src, dst = (t <= 0 and t % 2 == 0), (t >= 0 and t % 2 == 0)
        assert (src and dst) == (t == 0)
        defect = int(t == 0)
        gamma_shift = int(src)-int(t+2 <= 0 and (t+2) % 2 == 0)
        shifted = int(t+2 <= 0 and t % 2 == 0)-int(t+4 <= 0 and t % 2 == 0)
        assert shifted-gamma_shift == int(t+2 == 0)-defect
    for lp, lq, R in product([2, 5], [3, 7], [6, 9]):
        two_poles = mul([-1, 3], [1, 4])  # powers begin at -2
        for factor, value in [([0, Q(1, R)], -Q(lp, R)), ([0, lq], -lp*lq)]:
            expansion = mul(mul([0, lp], factor), two_poles)
            assert expansion[:3] == [0, 0, value]
    print("8-10  625 brackets, 81 residue balances, 35 denominator pairs (25 regular ratios),")
    print("      Kummer constants -log(p)/(2*pi), -log(p)*log(q) conditional on residues")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cross(x, y):
    return tuple(x[j]*y[k]-x[k]*y[j] for j, k in ((1, 2), (2, 0), (0, 1)))


def det3(rows):
    return dot(rows[0], cross(rows[1], rows[2]))


def shares(v, p):
    # D w = v x w for |v|=7. The projector for +7i is
    # (I-vv^t/49)/2 - iD/14. Store its real and imaginary parts separately.
    a2 = dot(v, v)
    assert a2 == 49
    d = cross(v, p)
    d2 = cross(v, d)
    stationary = tuple(Q(dot(v, p)*i, a2) for i in v)
    assert stationary == tuple(x+Q(y, a2) for x, y in zip(p, d2))
    re = tuple((x-y)/2 for x, y in zip(p, stationary))
    im = tuple(-Q(x, 14) for x in d)
    assert cross(v, re) == tuple(-7*y for y in im)
    assert cross(v, im) == tuple(7*x for x in re)
    assert not any(cross(v, stationary))
    assert dot(re, im) == dot(re, stationary) == dot(im, stationary) == 0
    assert dot(re, re) == dot(im, im)
    moving2 = dot(re, re)+dot(im, im)
    fixed2 = dot(stationary, stationary)
    assert 2*moving2+fixed2 == dot(p, p)
    assert fixed2 == Q(dot(v, p)**2, a2)
    # The two shares coincide. Do not assume rational sample axes have
    # the additional independence property of the paper.
    return moving2, fixed2, moving2


def points():
    # Section 12, rank two. P+ = (x+iy)(1,-i)/2.
    for x, y in product(range(-5, 6), repeat=2):
        re, im = (Q(x, 2), Q(y, 2)), (Q(y, 2), -Q(x, 2))
        assert (-re[1], re[0]) == (-im[0], -im[1])
        assert (-im[1], im[0]) == re
        assert dot(re, re)+dot(im, im) == Q(x*x+y*y, 2)
        assert tuple(2*a for a in re) == (x, y)
    # The same eigenvalues at two different axes, with different shares.
    axes = [(2, -3, 6), (0, 0, 7)]
    v, w = axes
    assert shares(v, (1, 0, 0)) == (Q(45, 98), Q(4, 49), Q(45, 98))
    assert shares(w, (1, 0, 0)) == (Q(1, 2), 0, Q(1, 2))
    for axis in axes:
        for p in product(range(-3, 4), repeat=3):
            shares(axis, p)
        # Adjugate formula for the 3-by-3 sample, checked on all columns.
        basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        for t in range(-5, 6):
            cols = [tuple(t*x-y for x, y in zip(e, cross(axis, e))) for e in basis]
            assert det3(cols) == t*(t*t+49)
            for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
                row = cross(cols[j], cols[k])
                assert row == tuple(t*t*e[i]+t*cross(axis, e)[i]+axis[i]*dot(axis, e)
                                    for e in basis)
        # Check the determinant product after left multiplication by diag(2,3,5).
        # This identity alone does not require skewness for this auxiliary form.
        for u, s in product([0, Q(-2, 3), Q(3, 5)], range(-3, 4)):
            mat = [tuple(g*(s*x-u*y) for x, y, g in zip(e, cross(axis, e), [2, 3, 5]))
                   for e in basis]
            assert det3(mat) == 30*s*(s*s+49*u*u)
    print("1, 11-12  121 rank-two and 686 rank-three vectors, axes (2,-3,6) and (0,0,7)")
    print("           Figure 1 unnormalized shares for (1,0,0): 45/98, 4/49, 45/98 vs 1/2, 0, 1/2")
    print("           22 adjugate tests, 42 determinant checks; no genericity inferred")


def order():
    # Sections 5 and 12, normalized by beta_J det S. Compare coefficients
    # and the scaled polynomial, not the analytic or arithmetic input.
    total = 0
    for r, u in product(range(9), [0, Q(-1, 5), Q(1, 3), Q(2, 7)]):
        d, e = divmod(r, 2)
        speeds = list(range(2, 2+d))
        W = [0]*e+[1]
        for a in speeds:
            W = mul(W, [(u*a)**2, 0, 1])
        m = next(i for i, x in enumerate(W) if x)
        assert m == (e if u else r)
        assert W[m] == (prod((u*a)**2 for a in speeds) if u else 1)
        if u:
            for t in (0, Q(3, 2), -1):
                assert moments(W, lambda j: (u*t)**j)/u**r == (
                    t**e*prod(t*t+a*a for a in speeds))
        total += 1
    print("5, 12  normalized W, first nonzero coefficient and scaling, 0 <= r <= 8,", total, "cases")


if __name__ == "__main__":
    boundaries()
    characters()
    interpolation()
    cup_and_factors()
    points()
    order()

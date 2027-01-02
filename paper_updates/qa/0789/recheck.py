"""Finite checks of the explicit examples in XV. These do not prove the cited results."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O")


def rhs(x, d=1):
    return x**3 - d*d*x


def count(p, d):
    # At good primes only. Include the point at infinity.
    assert (2*d) % p
    return 1 + sum((y*y-rhs(x, d)) % p == 0 for x, y in product(range(p), repeat=2))


def squarefree(n):
    return all(n % (i*i) for i in range(2, isqrt(abs(n))+1))


def representatives(b):
    return {a for a in range(-abs(b), abs(b)+1)
            if a and not b % a and squarefree(a) and (b < 0 or a > 0)}


def square_class(n):
    for a in representatives(n):
        if n//a > 0 and isqrt(n//a)**2 == n//a:
            return a
    raise AssertionError(n)


def local_test(a, p, m):
    # E'_{21}. No admissible pair (u,v) even with just p-primitivity.
    b = 4*21**2
    assert b % a == 0
    squares = {x*x % m for x in range(m)}
    for u, v in product(range(m), repeat=2):
        if u % p or v % p:
            assert (a*u**4 + (b//a)*v**4) % m not in squares


def points():
    # y/sqrt(21) is rational, as are the coordinates on the twist.
    x, y0 = Q(4, 3), Q(2, 9)
    assert rhs(x) == 21*y0*y0
    u, v = 21*x, 21*21*y0
    assert (u, v) == (28, 98) and v*v == rhs(u, 21)
    a, b = (u*u-21**2)/v, 42*u/v
    assert (a, b) == (Q(7, 2), 12)
    assert a*b/2 == 21 and a*a+b*b == Q(25, 2)**2
    assert rhs(-3, 21) == 36**2 and not rhs(-21, 21)
    slope = Q(0-(-36), -21-(-3))
    assert (slope**2+3+21, slope*(-3-u)+36) == (u, v)
    assert 2**3+4*2 == 4**2  # (2,4) on E'_1
    assert representatives(-1) == {-1, 1} and representatives(4) == {1, 2}
    classes = [square_class(t) for t in (-21**2, 21, 28)]
    assert classes == [-1, 21, 7]
    image = {square_class(prod(t**i for t, i in zip(classes, bits)))
             for bits in product(range(2), repeat=3)}
    assert len(image) == 8 and image == representatives(-21**2)
    excluded = representatives(4*21**2) - {1}
    assert excluded == {2, 3, 6, 7, 14, 21, 42}
    for a in sorted(excluded):
        if a == 2:
            local_test(a, 3, 27)
        else:
            p = 3 if a % 3 == 0 else 7
            local_test(a, p, p*p)
    assert (2*2//4, len(image)*1//4) == (2**0, 2**1)
    assert [count(p, 1) for p in (3, 5, 7)] == [4, 8, 8]
    assert count(5, 21) == 8
    assert {Q(i, j) for j in (1, 2) for i in range(-2, 3)
            if max(abs(i), j) == 2 and gcd(i, j) == 1
            and rhs(Q(i, j)) > 0} == {2, Q(-1, 2)}
    assert rhs(2) == 6 and rhs(Q(-1, 2)) == Q(6, 16)
    n, d = x.as_integer_ratio()
    assert ((n*n+d*d)**2, 4*n*d*(n*n-d*d)) == (625, 336)
    assert gcd(625, 336) == 1 and 625 == 5**4
    # Multiply the logarithmic primitivity inequality by 3 and exponentiate.
    assert 3**12 > 4**8
    print("5.1  P, P_21, triangle, Cremona relation, x(2P)=625/336 and height inequality agree")
    print("5.1  descent classes (2,2), (8,1), seven local exclusions, #E(F_p)=4,8,8 for p=3,5,7")


def bounds():
    # 3 < pi < 4 from the alternating series for 4 arctan(1).
    assert 4*sum(Q((-1)**i, 2*i+1) for i in range(8)) > 3
    assert 6**2 > 32
    assert Q(1, 20)**2 < Q(6**2, 32*21**2) < Q(8**2, 32*21**2) < Q(1, 10)**2
    assert 32*21**2 == 14112 and (6+1-2, 6+1-5) == (5, 2)
    # Integrate 1 + t^4/2 and sum positive terms of 2*atanh(2/3) = log(5).
    omega_lo = 4*(1+Q(1, 10))
    r_lo = 2*sum(Q(2, 3)**k/k for k in (1, 3, 5))
    assert omega_lo == Q(22, 5) and omega_lo*4/8 > 2
    assert (2*omega_lo*r_lo*4)**2 > 12**2*21
    assert Q(4, 13) < Q(3, 5)**2 and Q(3, 2)**2 < 5
    assert abs(6-count(5, 21)) == abs(6-count(5, 1)) == 2
    # e > 5/2 (in fact strict) gives J(1) < 2/5 < (1-1/10)/2.
    assert sum(Q(1, factorial(i)) for i in range(4)) > Q(5, 2)
    assert Q(2, 5) < (1-Q(1, 10))/2
    assert 2*Q(3, 5)/4 == Q(3, 10)
    assert sum(Q(3**i, factorial(i)) for i in range(10)) > 20
    assert 2*3 + Q(3, 10)*20 == 12
    print("5.3  rational margins at 2 and 12, assuming the displayed analytic bounds and identities")

# Laurent monomials in (pi, Omega, R, sqrt(21)), rational scalar first.
def term(q=1, pi=0, omega=0, height=0, root=0):
    return Q(q), pi, omega, height, root


def multiply(*args):
    q, *powers = zip(*args)
    return (prod(q), *(sum(column) for column in powers))


def divide(a, b):
    return multiply(a, term(1/b[0], *(-p for p in b[1:])))


def volumes():
    # Theoretical inputs: Tate types III and I_0^*, the volume formula,
    # the last mass column divided by the order of Sha, and the given period conventions.
    for p in (3, 7):
        assert len({0, (21//p) % p, -(21//p) % p}) == 3
        assert count(p, 1) == p+1
    for d in (1, 21):
        # (t+d)^3 - d^2(t+d) and -a4^2.
        assert all(rhs(t+d, d) == t**3+3*d*t**2+2*d*d*t for t in range(4))
        assert -(2*d*d)**2 == -4*d**4
    pi2 = term(2, pi=1)
    periods = [term(omega=1), term(omega=1, root=-1), term(omega=2, root=-1)]
    regulators = [term(), term(height=1), term(2, height=1)]
    first, second, leading, signed = [], [], [], []
    for n, r, c, omega, regulator in zip([1, 1, 2], [0, 1, 1], [2, 2*4*4, 2],
                                         periods, regulators):
        g1 = divide(term(4), multiply(regulator, *([pi2]*r)))
        g2 = divide(multiply(omega, term(c)), multiply(term(4), *([pi2]*n)))
        star = multiply(divide(g2, g1), *([pi2]*(n-r)))
        period = divide(omega, term(2**n))
        height = multiply(term((-1)**r), regulator)
        first.append(g1)
        second.append(g2)
        leading.append(star)
        signed.append(divide(star, multiply(period, height)))
    assert first == [term(4), term(2, -1, 0, -1), term(1, -1, 0, -1)]
    assert second == [term(Q(1, 4), -1, 1), term(4, -1, 1, 0, -1),
                      term(Q(1, 8), -2, 2, 0, -1)]
    for group in (first, second):
        assert multiply(*group[:2]) == multiply(term(8), group[2])
    assert leading[:2] == [term(Q(1, 8), omega=1), term(2, 0, 1, 1, -1)]
    assert multiply(*leading[:2]) == leading[2]
    assert signed == [term(Q(1, 4)), term(-4), term(Q(-1, 2))]
    assert multiply(*signed[:2]) == multiply(term(2), signed[2])
    # Columns (1,1), (1,-1) in the two-sheet lattice.
    a, b = (1, 1), (1, -1)
    assert abs(a[0]*b[1]-a[1]*b[0]) == 2
    assert signed[2][0]*prod(1+Q(1, p) for p in (3, 7)) == Q(-16, 21)
    print("5.2, 5.3, 10  two mass columns, factor 8, leading terms and signed bases 1/4,-4,-1/2")
    print("10  additive factor 1, enlarged coordinate -16/21, permutation lattice index 2")


def local_index():
    # §9.4, after clearing the denominator. Coefficients in ascending order.
    def square(c):
        return [sum(x*y for i, x in enumerate(c) for j, y in enumerate(c) if i+j == k)
                for k in range(len(c)*2-1)]

    num = square([1, 0, 1])
    assert num == [1, 0, 2, 0, 1]
    for s in (-1, 1):
        assert [x-4*s*y for x, y in zip(num, [0, -1, 0, 1, 0])] == square([-1, -2*s, 1])
    assert not {7, 2} & {x*x % 8 for x in range(8)}
    n2, g, a, tor = 4, 1, 2, 4
    index = n2 * 2**((a-1)*g)
    image = Q(2**a * tor, index)
    assert (index, image) == (8, 2)
    assert Q(tor, image) == Q(n2, 2**g) == 2
    print("9.4  three doubling numerators, [E:U_2]=8, log lattice 2 L_2, exponent +1")


def gluing():
    # The matrix of character values for C2^2. Inverse transform divides by four.
    H = [[(-1)**((i & j).bit_count()) for j in range(4)] for i in range(4)]
    for i, j in product(range(4), repeat=2):
        assert sum(H[i][k]*H[k][j] for k in range(4)) == 4*(i == j)
    for values in product((1, -1), repeat=4):
        ok = all(sum(a*b for a, b in zip(row, values)) % 4 == 0 for row in H)
        assert ok == (prod(values) == 1)
        if values == (-1, 1, 1, 1):
            assert not ok
    # Modulo 4, sum the coefficients with character + and - into two
    # matrices A and B. Their parities are scalar, with odd total augmentation.
    def det(x):
        a, b, c, d = x
        return a*d-b*c

    trials = 0
    for bit in (0, 1):
        for residues in product((0, 2), repeat=8):
            a = [r+bit*(i in (0, 3)) for i, r in enumerate(residues[:4])]
            b = [r+(1-bit)*(i in (0, 3)) for i, r in enumerate(residues[4:])]
            plus = [x+y for x, y in zip(a, b)]
            minus = [x-y for x, y in zip(a, b)]
            assert det(plus) % 4 == det(minus) % 4 in (1, 3)
            trials += 1
    # C2: odd pairs lift, and one extra digit recovers the two coefficients mod 2.
    for f, g in product((1, 3), repeat=2):
        a, b = (f+g)//2, (f-g)//2
        assert (a+b, a-b) == (f, g)
        assert (a % 2, b % 2) == ((1, 0) if f == g else (0, 1))
    # §13.1. A solution modulo 8 need not lift in that residue class.
    f, g = 1, 9
    assert f % 8 == g % 8 == 1
    x, z = (f+g)//2, (f-g)//2
    assert (x, z) == (5, -4) and (x+z, x-z) == (f, g)
    assert (x % 8, z % 8) != (1, 0)
    print("13.1  characters (1,9) agree mod 8, exact solution 5-4t changes residue")
    # In Z_2[i] as pairs in the basis (1,i), reduce coefficients separately.
    def mul(x, y):
        a, b = x
        c, d = y
        return a*c-b*d, a*d+b*c

    i, one = (0, 1), (1, 0)
    assert mul((0, -1), mul((1, 1), (1, 1))) == (2, 0)
    assert tuple(c % 2 for c in mul(i, i)) == one and i != one
    assert tuple(c % 2 for c in (0, -1)) != one
    print("1, 12-14  C2^2 sign patterns 16, rank-two mod-4 cases", trials,
          "and C2 precision, ramified example")
    assert trials == 512


if __name__ == "__main__":
    points()
    volumes()
    bounds()
    local_index()
    gluing()

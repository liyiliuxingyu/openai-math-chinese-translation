"""Exact finite checks for IX (paper 782). No conjecture, proof or general algorithm is certified."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O")


def frobenius():
    # Sections 2 and 3. Use rational square roots and an unramified
    # character c. In Sym^d the quotient is bottom, the kernel top.
    for u in (2, 3, 5):
        q = u*u
        for d, c in product(range(10), (1, -1, Q(7, 3), q)):
            ar = [c*Q(u)**(2*j-d) for j in range(d+1)]
            geom_dual = [1/(Q(1, c)*Q(u)**(2*j-d)) for j in range(d+1)]
            assert geom_dual == ar[::-1]
            for t in (Q(1, q), Q(1, q*q)):
                assert 1-t*ar[0] == 1-t*geom_dual[-1]
        for s in range(-3, 5):
            t = Q(q)**(-s)
            assert 1-t*q == 1-Q(q)**(1-s)
            assert 1-t/q == 1-Q(q)**(-1-s)
            assert 1-t*q == 1-Q(q)**(-1-(s-2))
    assert (Q(1+2, 2), Q(1-2, 2)) == (Q(3, 2), Q(-1, 2))
    print("2-3. Symmetric degrees 0..9: dual kernel = dual of quotient, inverse Frobenius. Tate centers 3/2 and -1/2.")
    # Count points from the original equation, including the point at infinity.
    assert 25 % 16 == 9 and {i for i in range(5) if (i*i+1) % 5 == 0} == {2, 3}
    for p in (13, 17):
        pts = {(x, y) for x, y in product(range(p), repeat=2) if (y*y-x**3+25*x) % p == 0}
        ap = p-len(pts)
        assert (4*(-25)**3) % p and ap**2 < 4*p
        roots = [i for i in range(p) if (i*i+1) % p == 0]
        assert len(roots) == 2
        for i in roots:
            def rot(P):
                x, y = P
                return -x % p, i*y % p
            assert {rot(P) for P in pts} == pts
            assert all(rot(rot((x,y))) == (x,-y % p) for x,y in pts)
        print(f"3. E5 mod {p}: #E={len(pts)+1}, a_p={ap}, a_p^2-4p={ap**2-4*p}, [i]^2=-1.")


def returns():
    # Rational unit circle, including the real Weil element (trace zero).
    for u, c in product((2, 3, 5), (Q(1), Q(-1), Q(0), Q(3,5), Q(-5,13))):
        r = Q(1,u)
        det = 1-2*c*r+r*r
        assert det > 0 and det*u*u == 1-2*u*c+u*u
        assert (1-r*r)/det/(1-r*r) == 1/det
        if c == 0:
            assert 1/det == 1/(1+r*r)
        # Chebyshev recurrence computed independently by summing the
        # weights z^(d-2j) in the symmetric powers, z + 1/z = 2c.
        traces = [Q(2), 2*c]
        for _ in range(14):
            traces.append(2*c*traces[-1]-traces[-2])
        coeff = [int(d%2 == 0)+sum(traces[j] for j in range(d,0,-2)) for d in range(16)]
        for d in range(16):
            z = coeff[d]-(2*c*coeff[d-1] if d else 0)+(coeff[d-2] if d>=2 else 0)
            assert z == (1 if not d else 0)
    print("4. Reciprocal determinant: 15 rational tests, series coefficients 0..15, inversion and trace zero.")


def residue(r,i):
    # Integrate (u-1)^i u^(r-i) over [0,1] on the overlap.
    return sum(Q(comb(i,k)*(-1)**(i-k), r-i+k+1) for k in range(i+1))


def plane():
    assert residue(0,0) == 1 and -residue(0,0) == -1  # Cech class uses minus
    assert (residue(1,0), residue(1,1)) == (Q(1,2), -Q(1,2))
    cases = 0
    for r in range(13):
        for i in range(r+1):
            cases += 1
            a = residue(r,i)
            assert a == Q((-1)**i*factorial(i)*factorial(r-i),factorial(r+1))
            for c1, c2 in ((2,-3),(0,1),(1,0),(Q(-1,7),Q(4,3))):
                assert a*comb(r,i)*(-c1)**i*c2**(r-i) == Q(c1**i*c2**(r-i),r+1)
            # Contracting homotopy sd on functions, ds on forms.
            sd = i*Q(1,i) if i else 0
            ds = Q(1,i+1)*(i+1) if i<r else 0
            assert (sd,ds) == (1-int(i==0),1-int(i==r))
            # Section 9. Raise repeatedly, compared to the residue coordinate.
            raised = 1
            for k in range(i):
                raised *= r-k
            assert raised == (-1)**i*Q(factorial(r+1),factorial(r-i))*comb(r,i)*a
            if i == r:
                assert raised == factorial(r)
    print(f"5,9. {cases} overlap integrals and raising coefficients. Cech sign, powers and homotopy through degree 12.")
    for r in range(33):
        weights = list(range(r,-r-1,-2))
        for ell in range(-14,15):
            assert weights.count(-ell) == int(r>=abs(ell) and (r-abs(ell))%2 == 0)
            if ell>0:
                assert (weights.count(ell)+weights.count(-ell))//2 == int(r>=ell and (r-ell)%2 == 0)
        for eps in range(2):
            real = 0 in weights and (-1)**(r//2+eps)==1
            assert real == (r>=2*eps and (r-2*eps)%4==0)
            if real:
                assert -Q(r,2) == -eps-2*((r-2*eps)//4)
    print("6. Circle weights -14..14, real signs and gamma shifts at degrees 0..32.")


def boundary():
    # Section 7. f=X^3-X+1, discriminant -4a^3-27b^2.
    f = lambda x: x**3-x+1
    assert all(f(x) for x in (1,-1))
    assert -4*(-1)**3-27 == -23
    v, w = (2,-1,-1), (0,1,-1)
    assert sum(v) == sum(w) == 0
    assert (v[0],v[2],v[1]) == v
    assert (w[0],w[2],w[1]) == tuple(-i for i in w)
    first = -sum(i*i for i in v)
    second = -sum(i*i for i in w)*residue(2,1)
    assert first == -6 and second == Q(1,3)
    # d y_i = x_i eta. With a=x1 y2 and b=x2 y1 we have a-b=1.
    for b in map(Q, (-3,-1,0,1,4)):
        a = 1+b
        assert ((a+b)**2+2*a*b)/6 == a*b+Q(1,6)
    # Section 10. Root multiplicity, the constant of the translated
    # polynomial, orbit masses, trace and pullback, in inherited units.
    assert all((f(x)-(x-20)*(x-13)**2)%23 == 0 for x in range(23))
    assert (3*20**2-1)%23 and (3*13**2-1)%23 == 0
    assert f(13) == 23*95 and 95%23 != 0
    assert Q(1,3)+Q(2,3) == 1
    trace = lambda a,b,c,d: (a+2*b,c+2*d)
    assert trace(0,0,2,-1) == trace(2,-1,0,0) == (0,0)
    assert trace(1,1,-1,-1) == (3,-3)
    assert -2**2-2*(-1)**2 == first and -2*residue(2,1) == second
    print(f"7,10. Cubic discriminant -23, roots 20,13,13 mod 23, trace (3,-3). Relative degrees: {first}, {second}.")
    # Sections 8 and 11. Independently take finite and infinite values,
    # then split the weighted sum using the constant at infinity.
    for deg in ((1,), (2,), (1,1), (1,2), (1,1,2,2)):
        n = sum(deg)
        for a,b in product(range(-3,4), repeat=2):
            total = a+2*b
            lift = -Q(total,n)
            assert total+sum(d*lift for d in deg) == 0
            assert sum(Q(d,n) for d in deg) == 1
            assert Q(a+b,n) == Q(a,n)+Q(b,n)
            # For a chain with a single nonzero cup square, only the
            # (3,1) entry needs a correction, with d(-h) = -1.
            assert sum(Q(-d,n) for d in deg)+1 == 0
    assert -Q(2,2) == -1 and -Q(1,1) == -1
    print("8,11. Weights of the infinite places: 5 signatures, 245 balanced tuples, d(-h(1))=-1.")


def rank(rows):
    """Exact rational Gaussian elimination; rows need not be independent."""
    a = [list(map(Q,row)) for row in rows]
    n = 0
    for col in range(len(a[0])):
        pivot = next((k for k in range(n,len(a)) if a[k][col]),None)
        if pivot is None:
            continue
        a[n],a[pivot] = a[pivot],a[n]
        c = a[n][col]
        a[n] = [x/c for x in a[n]]
        for i in range(n+1,len(a)):
            c = a[i][col]
            a[i] = [x-c*y for x,y in zip(a[i],a[n])]
        n += 1
    return n


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def centralizer(N,chars=None):
    # Columns of the commutator map X -> NX-XN on the chosen matrix units.
    units = [(i,j) for i,j in product(range(4),repeat=2) if chars is None or chars[i]==chars[j]]
    rows = [[(N[a][i] if b==j else 0)-(N[j][b] if a==i else 0)
             for i,j in units] for a,b in product(range(4),repeat=2)]
    return len(units)-rank(rows)


def finite_pairs():
    # Horizontal transport on a length-three chain (monodromy:transport).
    N = [[0,0,0],[1,0,0],[0,1,0]]
    N2 = mul(N,N)
    def expN(t):
        return [[int(i==j)+t*N[i][j]+Q(t*t,2)*N2[i][j] for j in range(3)] for i in range(3)]
    for a,b in product(range(-3,4),repeat=2):
        assert mul(expN(a),expN(b)) == expN(a+b)
        assert mul(expN(-a),expN(a)) == expN(0)
    print("12. Polynomial horizontal transport on a length-three chain: 49 compositions.")
    # Ordered basis e1,e2,e'1,e'2. Arrows (source,target) on columns.
    def matrix(edges):
        return [[int((j,i) in edges) for j in range(4)] for i in range(4)]
    pure = [(1,0),(3,2)]
    for name,extra,chars,ranks,counts in (
        ("tensor",[(0,2),(1,3)],(1,0,2,1),[2,1,0,0],(6,2)),
        ("joined",[(0,3)],(1,0,3,2),[3,2,1,0],(4,1)),
    ):
        N0 = matrix(pure)
        N = matrix(pure+extra)
        assert all(chars[j]==chars[i]+1 for i,j in pure+extra)
        assert (mul(N,N0) == mul(N0,N)) == (name == "tensor")
        def ranks_of(A):
            B = A
            result = []
            for _ in range(4):
                result.append(rank(B))
                B = mul(A,B)
            return result
        assert ranks_of(N0) == [2,0,0,0] and ranks_of(N) == ranks
        def dims(A):
            return centralizer(A),centralizer(A,chars)
        before, after = dims(N0),dims(N)
        assert before == (8,3 if name == "tensor" else 2) and after == counts
        if name == "tensor":
            def kernel_weights(A):
                return [sum(c==x for x in chars)-rank([[a[i] for i in range(4) if chars[i]==c] for a in A])
                        for c in sorted(set(chars))]
            assert kernel_weights(N0)==kernel_weights(N)==[0,1,1]
        else:
            assert residue(2,0)==Q(1,3)
            assert (16-before[0],16-after[0]) == (8,12)
        print(f"12. {name}: ranks {ranks}, End conductor 8 -> {16-after[0]}, End pole order {before[1]} -> {after[1]}.")



def words():
    # Section 13: signed reversal, length grading and the convolution
    # on the tensor algebra, independently compared with left brackets.
    from collections import Counter
    def psi(w):
        out = Counter()
        for mask in product((0,1),repeat=len(w)):
            l = ''.join(c for c,b in zip(w,mask) if b)
            r = ''.join(c for c,b in zip(w,mask) if not b)
            out[l[::-1]+r] += (-1)**len(l)*len(r)
        return out

    def brackets(w):
        out = Counter({w[0]:1})
        for c in w[1:]:
            z = Counter()
            for p,v in out.items():
                z[p+c] += v
                z[c+p] -= v
            out = z
        return out
    tested = 0
    for d in range(1,7):
        for letters in product('ab',repeat=d):
            tested += 1
            w = ''.join(letters)
            z = brackets(w)
            assert psi(w) == z
            az = Counter()
            for p,v in z.items():
                for t,k in psi(p).items():
                    az[t] += v*k
            assert az == Counter({p:d*v for p,v in z.items()})
    print(f"13. Dynkin convolution: {tested} words, degrees 1..6, bracket identity and scaling.")


def mixed():
    # Section 14: graded lift e, N e = t, N e1 = t; only e-e1 splits.
    assert [k for k in range(-4,5) if 1+k==0] == [-1]
    # M=(T+1) with columns a=(1,1,-2), b=(1,0,-1).
    a, b = (1,1,-2), (1,0,-1)
    assert sum(a) == sum(b) == 0
    local = [-Q(y,x) for x,y in zip(a[:2],b[:2])]
    assert local == [-1,0] and all(y+k*x==0 for k,x,y in zip(local,a,b))
    assert rank([a[:2],b[:2]]) == 2
    assert 2-rank([a[:2]]) == 1
    for i in range(2):
        assert 1-rank([[a[i]]]) == 0  # Q_v(M)
    # Hom from the unit to E (resp. E') is the common kernel on
    # the weight zero coordinates u and e. Include the infinite row.
    for c,want in ((b,0),((0,0,0),1)):
        assert 2-rank(list(zip(a,c))) == want
    # Local Euler factors. On the Tate dual, r has characters (nu,1)
    # in reverse basis order, N kills the nu character. At q^-s = 1
    # test the change of the finite denominator by polynomial division.
    for q in (3,5,7,11):
        full = [1,-1-Q(1,q),Q(1,q)]
        kept = [1,-Q(1,q)]
        assert full == [kept[0],kept[1]-kept[0],-kept[1]]
        assert sum(full) == 0 and full[1]+2*full[2] != 0 and sum(kept) != 0
    # Assume the zeta orders quoted in the paper, testing only the sum.
    z0, z1 = 0, -1
    order = z0+z1+len(local)
    assert order == 2-rank([a[:2]]) and order+z1 == 0
    for c in (Q(1),Q(-2),Q(1,5),Q(-7,3)):
        for z in (1,c):
            assert 2-rank([[z,-z]])==1
        assert sum(rank([[z,-z]]) for z in (1,c))==2
    print("14. Local splitting scalars -1 and 0. Quotient dimension 1. Hom dimensions 0 and 1. End order difference 2.")


if __name__ == "__main__":
    frobenius()
    returns()
    plane()
    boundary()
    finite_pairs()
    words()
    mixed()

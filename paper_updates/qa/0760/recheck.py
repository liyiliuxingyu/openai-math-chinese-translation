"""Finite calculations for paper 0760. These checks do not prove the general theorems."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path


def check(ok, name):
    if not ok:
        raise ValueError(name)


# Section 1. An elliptic model, split and period columns, and a rational product formula.
def introduction_760():
    # For y^2+y=x^3+x^2-2x, b2=4, b4=-4, b6=1, b8=-3.
    a1,a2,a3,a4,a6 = 0,1,1,-2,0
    b2, b4, b6 = a1*a1+4*a2, a1*a3+2*a4, a3*a3+4*a6
    b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
    disc = -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
    check(disc==389, "Weierstrass discriminant")
    # Work at small odd good primes only. 4 times the cubic plus 1
    # is the square of (2y+1). No rank assertion is tested here.
    samples = 0
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43):
        squares = {y*y%p for y in range(p)}
        N = 1 + sum((y*y+y-x**3-x*x+2*x)%p==0 for x,y in product(range(p),repeat=2))
        for d in (-2,-1,-4,1):
            count = 1 + sum((d*y*y-4*(x**3+x*x-2*x)-1)%p==0 for x,y in product(range(p),repeat=2))
            trace = (1 if d%p in squares else -1)*(p+1-N)
            check(p+1-count==trace, "twist of trace")
            samples += 1
    print("Weierstrass discriminant:",disc,"small-prime twist counts:",samples)
    mats = 0
    for w,u,h,m in product((F(1,3),F(5),F(2,7)),range(-4,5),(F(-3,4),F(2,5)),range(1,12)):
        v = -2*m*h
        for k in range(-5,6):
            area = abs(w*v - 0*(u+k*w))
            for real_components in (1,2):
                omega = real_components*w
                for t1,t2,sha in ((1,1,1),(2,3,49),(4,4,9)):
                    index = F(real_components*sha,2*m*t1*t2)
                    check(area*index==omega*abs(h)*F(sha,t1*t2), "rank-one integral scale")
                    mats += 1
    def units(n):
        p = 2
        while p*p<=n:
            e = 1
            while n%p==0:
                n //= p
                e *= p
            if e!=1:
                yield F(1,e)
            p += 1
        if n!=1:
            yield F(1,n)
    norms = 0
    for a,b in product(range(-50,51),range(1,51)):
        if not a or gcd(a,b)!=1:
            continue
        x = F(abs(a),b)
        for t in units(abs(a)):
            x *= t
        for t in units(b):
            x /= t
        check(x==1, "product of normalized absolute values")
        norms += 1
    print("Period and index factors:",mats,"rational product formula:",norms)


# Sections 2 to 4. Finite block models for the height determinant, tangent sign and integral scale.
def period_scales_760():
    # Determinants by a direct permutation expansion in dimension <= 5.
    def det(rows):
        n = len(rows)
        return sum((-1)**sum(p[i]>p[j] for j in range(n) for i in range(j))
                   * prod(row[k] for row,k in zip(rows,p))
                   for p in permutations(range(n)))

    def val(n,p):
        a = 0
        if n==0:
            raise ValueError("zero")
        while n%p==0:
            a += 1
            n //= p
        return a

    periods = 0
    for g,r,m in product((1,2),range(4),(2,4,6,10)):
        U = [[(3+i if i==j else 1) for j in range(g)] for i in range(g)]
        H = [[(7-2*i if i==j else 2*i-j) for j in range(r)] for i in range(r)]
        check(det(H)!=0, "sample height matrix")
        for k in range(-3,4):
            # Last block is indexed by Q_i on the left, P_j above.
            M = [U[i]+[k*U[i][0]+4*i-j for j in range(r)] for i in range(g)]
            M += [[0]*g+[-2*m*h for h in row] for row in H]
            target = det(U)*(-2*m)**r*det(H)
            check(det(M)==target, "lift sign, periods and loop changes")
            # Recover the original Lie rows by a unit triangular operation.
            N = M[:g]+[[a-b for a,b in zip(row,M[i%g])] for i,row in enumerate(M[g:])]
            check(det(N)==target, "Lie row change")
            # Coordinate change of the tangent quotient.
            J = [[int(j==i) if i<g else (i+j+k if j<g else -int(i==j))
                  for j in range(g+r)] for i in range(g+r)]
            check(det(J)==(-1)**r, "tangent sign")
            periods += 1
    print("Period blocks, triangular changes and tangent signs:",periods)
    # In Q[t]/(t^2), represent the unit 1+a*t by (1,a).
    def times(x,y):
        return (x[0]*y[0],x[0]*y[1]+x[1]*y[0])

    def power(x,n):
        z = (1,0)
        while n:
            if n%2:
                z = times(x,z)
            n //= 2
            x = times(x,x)
        return z
    lifts = 0
    for p,j in product((2,3,5,7,11),range(10)):
        q = p**j
        check(power((1,F(-1,q)),q)==(1,-1), "inverse cyclotomic sign")
        for a in range(-10,11):
            B = power(times((1,F(1,q)), (1,a)),q)
            error = -B[1]+1
            check(B[0]==1 and (error==0 or val(abs(error),p)>=j), "bounded lift perturbation")
            lifts += 1
    print("First-order sign and bounded-perturbation models:",lifts)
    samples = 0
    for r,m,c,t,td,sha in product(range(5),(2,4,10),(1,2,4),(1,2,3),(1,3,5),(1,9,25)):
        L = 2**r*c
        tors = 2**r*t
        BmodP = 2**r*tors
        for I in range(1,gcd(BmodP,L)+1):
            if BmodP%I or L%I:
                continue
            h1,h2,h3 = BmodP//I,L*sha//I,m**r*td
            scale = F(h2,h1*h3)
            check(scale==F(L*sha,tors*m**r*td*2**r),"strict lattice")
            check(F((2*m)**r,c)*scale==F(sha,t*td),"cancellation of m and components")
            samples += 1
    check(F(2,4*2)==F(1,4) and val(4*2,2)==3, "circle in units of pi")
    print("Strict lattice and period cancellations:",samples,"circle exponent:",-val(8,2))


# Sections 5 and 6. Point counts, valuation shifts, oriented loops; all finite examples only.
def punctures_760():
    def v(n,p):
        a = 0
        if n<=0:
            raise ValueError(n)
        while n%p==0:
            n //= p
            a += 1
        return a

    def order(x,p):
        return v(x.numerator,p)-v(x.denominator,p)

    primes = [p for p in range(2,80) if all(p%d for d in range(2,p))]
    counts = 0
    for p in primes:
        chi = 0 if p==2 else 1 if p%4==1 else -1
        if p!=2:
            n = sum((x*x+y*y-1)%p==0 for x,y in product(range(p), repeat=2))
            check(n==p-chi,"norm-one reduction")
        # Arithmetic Frobenius with char. polynomial X^2-aX+p for the
        # small good primes of the example. Det(1-F^-1)=(p+1-a)/p.
        N = 1+sum((y*y+y-x**3-x*x+2*x)%p==0 for x,y in product(range(p),repeat=2))
        a = p+1-N
        # companion inverse is [a/p,1;-1/p,0]
        check(1-F(a,p)+F(1,p)==F(N,p),"local determinant")
        for size in ([N,p-1] if p==2 else [N,p-1,p-chi]):
            for d,b in product(range(1,5),range(2,6)):
                # Models with the same dimension (=d) on the d-fold product.
                J = size**d*p**((b-1)*d)
                fixed = b*d-v(J,p)
                check(fixed+order(F(size,p)**d,p)==0, "crystalline cancellation")
                for ell in primes:
                    change = fixed if p==ell else -v(size**d,ell)
                    check(change==order(F(p,size)**d,ell),"local lattice exponent")
                counts += 1
    norms = 0
    for j in range(3,10):
        m = 2**j
        for x,y in product(range(m),repeat=2):
            if (x*x+y*y-1)%m:
                continue
            units = [(x,y),(-y,x),(-x,-y),(y,-x)]
            check(sum((a-1)%4==b%4==0 for a,b in units)==1,"unique Gaussian unit modulo four")
            norms += 1
    check(2-v(4,2)==0,"ramified logarithm and torsion")
    def circle(S):
        factor = F(1,8)
        for p in S:
            chi = 0 if p==2 else 1 if p%4==1 else -1
            factor *= F(p-chi,p)
        idx = {ell:order(factor,ell) for ell in primes if order(factor,ell)}
        # This equality only uses the finite factorizations of the samples.
        check(prod(F(ell)**k for ell,k in idx.items())==factor,"circle index product")
        return idx,2*factor
    check(circle([2])==({2:-3},F(1,4)), "initial circle")
    check(circle([2,3])==({2:-1,3:-1},F(1,3)), "inert three")
    for j in range(1,len(primes)+1):
        circle(primes[:j])
    print("Local determinant and lattice samples:",counts,"Gaussian unit checks:",norms)
    print("Circle indices and coefficient of pi after adding 3:",circle([2,3]))
    # On the negative line the archimedean term uses |a|; the
    # nonarchimedean shifts use ell^(-v_ell(a)). Test after exponentiating.
    samples = 0
    for a,b in product(range(-40,41),range(1,41)):
        if a==0 or gcd(abs(a),b)!=1:
            continue
        t = F(abs(a),b)
        check(t*prod(F(ell)**(-order(t,ell)) for ell in primes)==1,"oriented product")
        for d in (F(1,7),F(3,2),F(8)):
            check((d*t)**2==d*d*t*t,"real length of complexification")
        samples += 1
    print("Oriented rational examples:",samples)


# Section 7. Restriction, a projector correction and signs in the relative cone.
def restrictions_760():
    # On the summand (x,2y,y), recovery on the first two entries
    # would require 2*b=1. Work mod 2 to rule out *every* integer b.
    check(all(2*b%2!=1 for b in range(2)), "integral obstruction")
    check(gcd(2,1)==1,"primitive column")
    check((2*1)%2==0 and 1%2!=0, "third entry survives mod two")

    # From a short interval of rank one to a long interval of rank
    # three. lambda(x,y)=(x,y,a*x+b*y) and pi(x,y)=x.
    samples = 0
    for a,b,u,w,v in product(range(-2,3),repeat=5):
        def lam(x,y):
            return x,y,a*x+b*y

        def r(X,Y,Z):
            error = Z-a*X-b*Y
            return X+u*error, Y+w*error

        def corrected(X,Y,Z):
            x,y = r(X,Y,Z)
            # s(e)=(e,v*e) and tau(X,Y,Z)=X.
            return x+(X-x), y+v*(X-x)

        for x,y in ((1,0),(0,1)):
            check(r(*lam(x,y))==(x,y)==corrected(*lam(x,y)), "long retraction")
        for col in ((1,0,0),(0,1,0),(0,0,1)):
            out = lam(*corrected(*col))
            check(out[0]==col[0] and lam(*corrected(*out))==out,"preserving short reading")
        samples += 1

    # Idempotents on a plane, with two possibly different images.
    def dot(A,B):
        return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*B)) for row in A)

    def add(A,B,f=1):
        return tuple(tuple(a+f*b for a,b in zip(x,y)) for x,y in zip(A,B))

    I = ((1,0),(0,1))
    idem = []
    for a,b,c,d in product(range(-3,4),repeat=4):
        M = ((a,b),(c,d))
        if dot(M,M)==M:
            idem.append(M)
    same = 0
    for P,Q in product(idem,repeat=2):
        X = add(Q,dot(dot(Q,P),add(I,Q,-1)))
        check(dot(X,X)==X and dot(Q,X)==X and dot(X,Q)==Q,"projector onto im Q")
        if dot(P,Q)==Q and dot(Q,P)==P:
            check(X==P, "equal images return P")
            same += 1
    print("Short and long restrictions:",samples,"projector pairs:",len(idem)**2,"same image:",same)

    # For c in (1,ell), model the phase by u=exp(t) in [1,ell);
    # compare the minimal a with ell^a/u>=c, including equality.
    legs = 0
    for ell in (2,3,5,7,11):
        for c in [F(j,4) for j in range(5,4*ell)]:
            for u in [F(i,4) for i in range(4,4*ell)]+[ell/c]:
                a = next(k for k in range(3) if F(ell)**k>=c*u)
                check(a==(1 if u<=ell/c else 2),"cutoff and endpoint")
                legs += 1
    # With the injection v -> (0,-v), the difference of lifts f-b
    # in kernel coordinates is B-F. Use two coordinates and d(x,y)=x.
    edges = 0
    for z,B,F0 in product(range(-10,11),repeat=3):
        betti = (1,z,B)
        filtered = (1,z,F0)
        diff = tuple(f-b for b,f in zip(betti,filtered))
        def inc(v):
            return (0,0,-v)
        check(diff==inc(B-F0) and inc(F0-B)==tuple(-a for a in diff),"Deligne sign")
        edges += 1
    print("Leg endpoints and cutoffs:",legs,"opposite edge and period coordinates:",edges)


# Section 8. Signs, finite differences, the Newton coefficient and interpolation on a finite puncture set.
def curve_paths_760():
    # Cylinder: first coordinate is loop angle, second the path parameter.
    # det(outward normal, increasing angle) on each end.
    start, end = (0,-1),(0,1)
    def orientation(n):
        return -n[1]
    winding = 0*orientation(start) + 1*orientation(end)
    check((orientation(start),orientation(end),winding)==(1,-1,-1) and -winding==1,"torus boundary signs")
    signs = 0
    for N,m in product(range(2,24),range(1,9)):
        for r in range(m*N):
            # Root-of-unity exponents: transport is inverse, and raising
            # the value to the m-th power descends from level m*N to N.
            t = -r%(m*N)
            check(m*t%(m*N)==m*((-r)%N),"Cartier level map")
            check((t+r)%(m*N)==0,"negative Chern sign")
            signs += 1

    differences = 0
    for d in range(1,10):
        for shift in (-2,-1,1,2):
            column = [prod((i+1)*x*shift+2-i for i in range(d)) for x in range(d+2)]
            for j in range(d+1):
                column = [b-a for a,b in zip(column,column[1:])]
            check(column==[0],"length of pure tensor column")
            differences += 1
    # Generate power sums modulo decomposable Chern monomials.
    for m in range(2,31):
        # p_m-e1*p_{m-1}+...+(-1)^m*m*e_m = 0.
        coeff = -(-1)**m*m
        check((-1)**(m-1)*prod(range(1,m))*F(coeff,prod(range(1,m+1)))==1,"primitive Newton coefficient")
        for i in range(1,3*m+2):
            if i>2*m-1:
                check(-i<1-2*m,"upper weight cutoff")
            if i<m:
                check(-2*i>1-2*m,"lower weight cutoff")

    def falling(n,b):
        return prod(n-j for j in range(b))

    def lagrange(h,linear):
        # Coefficients of the Lagrange basis at x^0 or x^1.
        weights = []
        for j in range(1,h+2):
            row = [F(1)]
            for k in range(1,h+2):
                if k!=j:
                    row = [F(x-k*y,j-k) for x,y in zip([0]+row,row+[0])]
            weights.append(row[int(linear)])
        return weights

    samples = 0
    for h in range(2,10):
        N = (h+1)**2*2
        w1,w0 = lagrange(h,True),lagrange(h,False)
        for a,b,c in product(range(h+1),repeat=3):
            if a+2*(b+c)>h or a+b+c==0:
                continue
            # a handles and b,c distinct labels assigned to two punctures.
            p = [F(j**a*falling(j*j,b)*falling(j*j,c),falling(N,b+c)) for j in range(1,h+2)]
            check(sum(x*y for x,y in zip(w1,p))==int(a==1 and b+c==0),"handle coefficient")
            # Reserve a lift of the first puncture. Constant terms with
            # multiple copies of the same peripheral still bracket to zero.
            q = [F(j**a*falling(j*j-1,b)*falling(j*j,c),falling(N-1,b+c)) for j in range(1,h+2)]
            const = sum(x*y for x,y in zip(w0,q))
            check(const==(0 if a+c else F(falling(-1,b),falling(N-1,b))),"reserved coefficient")
            samples += 1
    print("Cylinder winding:",winding,"Cartier sign and level samples:",signs,
          "finite differences:",differences,"Newton weights:",29,"interpolations:",samples)


# Sections 9 and 10. Finite polynomial identities and ranges for jets. No period ring is constructed.
def lattice_jets_760():
    from math import comb, factorial

    # Test translation on a binomial basis of monomials, including the inverse.
    shifts = 0
    for n, x, b in product(range(13), (F(-3,4),F(0),F(1),F(7,5)), (F(-2),F(1,2),F(2,3))):
        vals = [F(comb(n,i))*b**(n-i) for i in range(n+1)]
        check(sum(c*x**i for i,c in enumerate(vals))==(x+b)**n, "translation on monomials")
        for k in range(n+1):
            check(sum(vals[i]*comb(i,k)*(-b)**(i-k) for i in range(k,n+1))==int(k==n),"inverse translation")
        shifts += 1

    # d_pq=d_q*xi_q: specialize u^(q/p) to the integer v.
    # On a jet with weights k the layer i contributes once for each k>i.
    layers = places = boxes = 0
    for p in [2,3,5,7,11,13]:
        for v in [-3,-1,0,1,4]:
            check((v-1)*sum(v**i for i in range(p))==v**p-1,"adjacent legs")
        for w in range(p+2):
            check((F(w,p-1)<1)==(w<p-1),"strict threshold for the elementary divisors")
            check((gcd(factorial(w),p)==1)==(w<p),"first factorial divisible by p")
            if w>p:
                continue
            for weights in product(range(w+1),repeat=3):
                def layer(i):
                    return sum(k>i for k in weights)
                check(sum(layer(i) for i in range(w))==sum(weights),"step layers")
                check(sum(min(k,w) for k in weights)==sum(weights),"diagonal truncation")
                layers += 1
        for j in range(1,p+1):
            check(all(gcd(factorial(i),p)==1 for i in range(j)),"integral divided powers through the jet")
            places += 1
        for x,y in product(range(1,p+1),repeat=2):
            j = x+y-1
            if j>p:
                continue
            check(all(i>=x or j-i>=y for i in range(j+1)),"power of (u,v) in the rectangle")
            # u^(x-1)v^(y-1) survives in this rectangle (in a polynomial ring).
            check((x-1)+(y-1)==j-1 and min(x-1,y-1)>=0,"boundary witness")
            boxes += 1

    # Integral calculation in Z[U,V]/(Phi_{p^e}(U)).
    # Use U^(p^e)=1 while multiplying; reduce the top block by the
    # monic cyclotomic polynomial only at the end. Coefficient keys are
    # (V-degree,U-degree). Check blocks starting at different offsets.
    blocks = ranks = 0
    for p,e in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(3,3),(5,1),(5,2),(7,1)]:
        m, h = p**e,p**(e-1)
        d = m-h
        exponents = [a for a in range(1,3*m+1) if a%p]
        for off in range(d+1):
            poly = {(0,0):1}
            for a in exponents[off:off+d]:
                nxt = {}
                for (i,k),c in poly.items():
                    pos,neg = (i+1,k),(i,(k+a)%m)
                    nxt[pos] = nxt.get(pos,0)+c
                    nxt[neg] = nxt.get(neg,0)-c
                poly = {z:v for z,v in nxt.items() if v}
            for (i,k),c in list(poly.items()):
                if k>=d:
                    for l in range(p):
                        z = (i,k-d+l*h)
                        poly[z] = poly.get(z,0)-c
            check({z:v for z,v in poly.items() if v}=={(l*h,0):1 for l in range(p)},"cyclotomic block")
            blocks += 1
        for M,j in product(range(1,3*d+4),range(1,9)):
            a = sum(max(0,j-i//d) for i in range(M))
            # Count basis pairs by layer instead, including the partial block.
            check(a==sum(min(M,u*d) for u in range(1,j+1)),"Newton exponents")
            ranks += 1
    print("09-10: shifts=%d, weights=%d, divided-power orders=%d, rectangular jets=%d, cyclotomic blocks=%d, Newton counts=%d" %
          (shifts,layers,places,boxes,blocks,ranks))


# Section 11. Frequency rounding, short half-open leg intervals, cyclic coefficients and edge times.
def leg_cutoffs_760():
    from math import ceil

    def up(p,c,x):
        # x=exp(-t); q is a power of p. No transcendental comparisons.
        q = F(1)
        while q*x < c:
            q *= p
        while q*x >= c*p:
            q /= p
        check(q*x >= c > (q/p)*x, "least frequency")
        return q

    shifts = intervals = tight = edges = cyclic = 0
    for p in (2,3,5,7,11):
        for x in (F(1),F(2,p+1),F(p+1,2*p),F(p+3,4*p)):
            for a in (F(1,p),F(1),F(3,2),F(p,2),p*x,x/p,F(7,4)):
                low = up(p,a,x)
                for d in range(-3,4):
                    check(up(p,a,x/F(p)**d)==F(p)**d*low,"change of phase lift")
                    shifts += 1
                for b in sorted({a*p, a*(p+1)/2, low*x, a+F(1,100*p)}):
                    if not a<b<=p*a:
                        continue
                    fset = [F(p)**i for i in range(-6,10) if a<=x*F(p)**i<b]
                    check(len(fset)<=1,"at most one leg")
                    if not fset:
                        check(up(p,b,x)==low,"empty interval")
                    else:
                        f, = fset
                        q = x*f
                        check(q/p<a<=q<b<=p*q and f==low,"source cutoff")
                        for c in (b,(b+p*a)/2,p*a):
                            check(up(p,c,x)==p*f,"target cutoff")
                        if b==p*a:
                            tight += 1
                    if b==p*a:
                        check(len(fset)==1,"right endpoint excluded even at equality")
                    intervals += 1
        for n,j in product((1,2,3),(1,2,3)):
            m, big = p**n,p**(n+j)
            for v in (0,1,2,m-1,m,m+1,big-1,big,big+1):
                check(((v%m)*p**j)%big==(p**j*v)%big,"projection then injection")
                check((p**j*(v%m)%big==0)==(v%m==0),"cyclic inclusion")
                cyclic += 1

    # Times are rational in units of log(ell) in this finite test.
    for span, offset in product((F(a,12) for a in range(1,97)),(F(j,12) for j in range(12))):
        count = sum(0<offset+n<span for n in range(-1,10))
        check(count<=ceil(span) and count<=span+1,"strictly interior times")
        if span<=1:
            check(count<=1,"short good edge")
        edges += 1
    print("11: shifted cutoffs=%d, short intervals=%d (b=pa: %d), cyclic projections=%d, edge time classes=%d" %
          (shifts,intervals,tight,cyclic,edges))


# Sections 12 and 13. Interpolation, truncated expansions and a finite partition check.
def path_interpolation_760():
    from math import comb,ceil,floor,factorial
    from collections import defaultdict

    # Full Hermite table for a split degree-0-genus example.
    # Nodes come in pairs. Test zero depths and both ends of redistribution.
    def rank(rows):
        A = [list(map(F,row)) for row in rows]
        k = 0
        for j in range(len(A[0])):
            i = next((i for i in range(k,len(A)) if A[i][j]),None)
            if i is None:
                continue
            A[k],A[i] = A[i],A[k]
            for i in range(k+1,len(A)):
                if not A[i][j]:
                    continue
                ratio = A[i][j]/A[k][j]
                A[i] = [a-ratio*b for a,b in zip(A[i],A[k])]
            k += 1
        return k

    tables = 0
    for size in [1,2,3]:
        for a,b in product(range(2*size+1),repeat=2):
            depth = [a,2*size-a,b,2*size-b]
            rows = []
            for x,l in zip((-2,2,-1,1),depth):
                check(-size+size*(1-F(l,size))==-l,"logarithmic singular part")
                for j in range(l):
                    rows.append([comb(k,j)*x**(k-j) if k>=j else 0 for k in range(4*size+1)])
            check(len(rows)==4*size==rank(rows),"one-dimensional simultaneous kernel")
            tables += 1
    for s in [F(i,j) for i in range(12) for j in range(1,7)]:
        check(1<=len(range(floor(s),ceil(s)+1))<=2,"extra Taylor conditions")

    def mul(a,b,n):
        z = defaultdict(int)
        for x,c in a.items():
            for y,d in b.items():
                if len(x+y)<=n:
                    z[x+y] += c*d
        return {x:y for x,y in z.items() if y}

    one = {"":1}
    words = 0
    for n in range(1,5):
        letter = {}
        for x in ('a','b'):
            letter[x] = {"":1,x:1}
            letter[x.upper()] = {x*i:(-1)**i for i in range(n+1)}
        def expand(word):
            v = one
            for x in word:
                v = mul(v,letter[x],n)
            return v
        for word in product('aAbB',repeat=4):
            inv = tuple(x.swapcase() for x in word[::-1])
            check(expand(word+inv)==one,"Magnus inverse")
            if n>=2:
                check(expand("ab")!=expand("ba"),"noncommutative order")
            words += 1

    # Probability over every ordering on small cycles. Compare directly
    # to 1-b/a, a stronger rational bound than the logarithmic estimate.
    tested = 0
    for n in range(3,8):
        V = range(n)
        def ball(r):
            return {i for i in V if min(i,n-i)<=r}
        R = n//2+1
        factor = 1
        for r in range(1,R+1):
            small,big = ball(r-1),ball(r+1)
            B = [{(i+x)%n for x in ball(r)} for i in (-1,0,1)]
            bad = 0
            for order in permutations(V):
                assigned = [next(i for i in order if i in b) for b in B]
                if len(set(assigned))!=1:
                    bad += 1
                    check(next(i for i in order if i in big) not in small,"inner ball condition")
                tested += 1
            check(F(bad,factorial(n))<=1-F(len(small),len(big)),"conditional failure")
            factor *= F(len(big),len(small))
        check(factor==F(len(ball(R))*len(ball(R+1)),len(ball(0))*len(ball(1))),"telescoping")
    print("12-13: paired Hermite matrices=%d, truncated word identities=%d, cyclic order-radius tests=%d" %
          (tables,words,tested))


# Sections 14 and 15. Profile weights, paired jet counts, Taylor powers and obstruction lengths.
def collisions_760():
    from math import comb, floor

    widths = degrees = splits = taylor = dual = 0
    for m, e, ne, den, dur in product([1,2,4], [1,2,5], [1,2,3], [1,2,5], [1,3,4]):
        b,d = F(7,3),F(dur,den)
        weights = [F(e,e*m)]*m
        slots = [w*d/b for w in weights]
        other = [F(j+1,den) for j in range(ne)]
        expanded = [s*prod(u/b for u in other) for s in slots]
        check(sum(weights)==1 and sum(slots)==d/b,"local weights and total slot length")
        check(sum(expanded)*b*prod(b/u for u in other)==d,"normalizations with extra axes")
        for j in range(1,5):
            check(sum(F(e,e*m*j) for _ in range(j))==weights[0],"weight pullback")
        widths += 1

    for D,a,r in product(range(2,26,2),range(1,13),[1,2,5]):
        w = F(1,r)
        K = a*D*r
        E = D//2
        start,stop = [D,D],[3*D//2]+[1]*E
        check(sum(start)==sum(stop)==2*D,"two complete divisors")
        check(sum(w*e/D for e in stop[1:])==2*w/4,"auxiliary quarter")
        for points in [start,stop]:
            check(sum(floor(K*w*e/D) for e in points)==2*a*D,"jet counts")
        degrees += 1
        for e,step in product(set(start+stop),range(15)):
            x = F(2*a*e*step,14)
            i,j = floor(x),floor(2*a*e-x)
            check(2*a*e-1<=i+j<=2*a*e,"redistribution after flooring")
            check(i+e+2+j+e+2>(2*a+1)*e,"convolution row bound")
            splits += 1

    # Expand (u-delta)^q g(u) directly, retaining trial g coefficients.
    # Compute the same coefficient using the binomial expansion separately.
    for K,w in product(range(1,47),[F(1),F(1,2),F(1,3),F(2,5)]):
        s0,sm,s1,H = w,5*w/4,3*w/2,10
        check(s0/sm+F(1,H)<1,"strict convolution inequality")
        q = floor(K*s1)
        g = [1,-3,4,3]
        for delta in [-2,0,3]:
            v = g[:]
            for _ in range(q):
                v = [a-delta*b for a,b in zip([0]+v,v+[0])]
            for j in range(floor(K*sm)):
                check(q-j>=K*(s1-sm)>0,"displacement order after flooring")
                factor = sum(c*comb(q,j-l)*(-delta)**l for l,c in enumerate(g) if l<=j)
                check(v[j]==(-delta)**(q-j)*factor,"displacement factor")
                taylor += 1

    # All triples of subspaces of F_2^3, including ones without full detection.
    def join(A,B):
        return frozenset(a^b for a in A for b in B)
    def dim(A):
        n = len(A)
        check(n>0 and not n & (n-1),"subspace size")
        return n.bit_length()-1
    spaces = set()
    for bits in range(128):
        A = frozenset([0]+[i for i in range(1,8) if bits & (1<<(i-1))])
        if join(A,A)==A:
            spaces.add(A)
    check(len(spaces)==16,"all subspaces")
    for A,B,C in product(spaces,repeat=3):
        P,Q,R = join(A,B),join(A,C),join(B,C)
        J = join(P,C)
        check(dim(P&Q&R)==sum(map(dim,(P,Q,R)))-2*dim(J),"obstruction length")
        dual += 1
    print("760 profile weights, table depths, redistributions, Taylor coefficients, dual triples:",
          widths,degrees,splits,taylor,dual)


# Sections 16 and 17. Ordered label products, telescoping, residual ranks and rounding.
def integral_columns_760():
    from math import factorial, floor

    # Integral unitriangular 3-by-3 matrices. Keep the order of multiplication.
    def times(x,y):
        a,b,c = x
        d,e,f = y
        return a+d,b+e,c+f+a*e
    def inv(x):
        a,b,c = x
        return -a,-b,a*b-c
    def between(x,y):
        return times(inv(x),y)
    def diff(x,y):
        return tuple(a-b for a,b in zip(x,y))
    def sandwich(x,t,s,y):
        # x(t-s)y, with zero diagonal in the middle.
        a,b,c = diff(t,s)
        return a,b,c+x[0]*b+a*y[1]
    def mod(x,m):
        return tuple(a%m for a in x)

    ordered = residual = ratios = lifts = counts = 0
    group = [(1,0,3),(0,1,0),(3,-1,2),(-1,3,4),(0,0,0),(2,-3,-6)]
    check(times(group[0],group[1])!=times(group[1],group[0]),"noncommuting labels")
    for i,j,r,s in product(group,repeat=4):
        b,c = between(r,i),between(s,j)
        old = between(i,j)
        new = between(b,c)
        check(diff(old,new)==sandwich(inv(i),s,r,c),"first approximation error")
        r1,s1 = times(i,r),times(j,s)
        b1,c1 = between(r1,i),between(s1,j)
        ti,tj = between(r1,r),between(s1,s)
        check(times(b1,inv(b))==ti and times(c1,inv(c))==tj,"change on refinement cells")
        for n in (4,6,12,25):
            u,v = mod(ti,n),mod(tj,n)
            delta = sandwich(inv(b1),v,u,c)
            lhs = diff(between(b1,c1),new)
            for M in range(2,n+1):
                if n%M==0:
                    check(mod(lhs,M)==mod(delta,M),"increment at a divisor of cover modulus")
                    ordered += 1

    # All binary auxiliary masks. For four equally large classes in each
    # tensor coordinate, require class 0 at each of the first j coordinates.
    for b in range(1,13):
        for choices in product([0,1],repeat=b):
            V = [1]
            total = 0
            for D in choices:
                total += (1-D)*V[-1]
                V.append(D*V[-1])
            check(total+V[-1]==1,"corrected column augmentation")
            residual += 1
        if b<=6:
            hist = [0]*(b+1)
            for w in product(range(4),repeat=b):
                for j in range(b+1):
                    hist[j] += int(not any(w[:j]))
            for j,s in enumerate(hist):
                check(F(s,4**b)==F(1,4**j),"residual tensor dimension")
                ratios += 1

    for M,Q in product(range(2,75),range(1,80)):
        m = M*(Q//M+1)
        check(m-M<=Q<m<=Q+M<=M*(Q+1),"first multiple above threshold")
        counts += 1

    # Certify floor(exp(j/2)) using rational lower and upper Taylor sums;
    # bound the tail by the first omitted term and a geometric series.
    def scale(j):
        x = F(j,2)
        t = lo = F(1)
        for k in range(1,72):
            t *= x/k
            lo += t
        hi = lo+t*x/72/(1-x/73)
        check(floor(lo)==floor(hi),"certified factorial scale")
        return factorial(floor(lo))
    tower = [scale(j) for j in range(3,11)]
    for d,m in zip(tower,tower[1:]):
        check(m%d==0,"compatible factorial tower")
        for a in range(-11,12):
            for off in range(-3,4):
                b = a+d*off
                if abs(a)+abs(b)<d:
                    check(a==b and a%d==(b%m)%d,"separation of small lifts")
                    lifts += 1
    roundings = 0
    for num,den in product(range(-42,43),range(1,25)):
        z = F(num,den)
        vals = [floor(2**j*z+F(1,2)) for j in range(9)]
        for a,b in zip(vals, vals[1:]):
            check(abs(b-2*a)<=3,"rounding tower increment")
            roundings += 1
    print("760 ordered path congruences, telescoping, tensor ratios, thresholds, small lifts, rounding:",
          ordered,residual,ratios,counts,lifts,roundings)


# Sections 18 and 19. Descent, endpoint shifts, scalar bounds and exact prefix correction.
def continuation_760():
    from math import ceil
    compat = slots = sums = estimates = corrected = 0
    for p,n,r in product([2,3,5],range(1,5),range(1,4)):
        m = p**n
        b = p**r
        for a in range(-6,7):
            for x in range(-8,9):
                top = (a*x)%(b*m)
                embed = (a*(x%m)%m)*b
                check(embed==(top*b)%(b*m),"descent through coefficient inclusion")
                if a%m==0:
                    check(embed==0 and top%m==0,"vanishing after descent")
                compat += 1

    for c,lam,B,T0,F0 in product([F(1,8),F(2),F(7,5)], [F(0),F(1,3),F(2)],
                                  range(1,7),range(6),[F(0),F(7,3)]):
        H = 1+lam+B
        T = H*c+T0
        t = -(1+lam)*c
        D = (-t,c*F0)
        after = (D[0]+B*c,D[1]-c*F0)
        end = T+H*c-B*c
        check(after==(H*c,0) and end>=T,"shift on the twist and reading")
        check(end+H*c==T+H*c-t and t-B*c==-H*c,"duration preserved before shortening")
        check(lam*c+B*c==(H-1)*c,"two tail inclusions")
        slots += 1

    rho = F(11,10)
    for c,B,n in product([F(1,4),F(3,2),F(7,5)], [1,2,7],range(1,35)):
        cuts = [c/rho**i for i in range(n+1)]
        check(sum(B*z for z in cuts[1:])==B*(c-cuts[-1])/(rho-1)<=B*c/(rho-1),
              "finite shifts")
        check(all(a+B*b==(rho+B)*b for a,b in zip(cuts,cuts[1:])),"stage width")
        sums += 1
    # Rational upper bound using 2 < e < 3 on this finite parameter list.
    for u,c,b,r,fac in product(range(1,9),[F(1,5),F(4,3),F(3),F(8)],
                                 [F(1,3),F(1),F(11,7)],range(1,6),[1,2,7]):
        n = 240*u
        count = (n+1)*ceil(b/c)*ceil(fac*c/b)
        err = count*(F(1,2**n)+2*r*c/rho**n/b)
        check(err<F(1,2*3**u),"both continuation errors on the sample")
        estimates += 1

    # Tail inclusion I(s)=(0,s), prefix pi(a,b,c)=(a,b), section j(a,b)=(a,b,h*a+k*b).
    for a,b,c,h,k in product(range(-3,4),repeat=5):
        e = (a,b,c)
        def J(x,y):
            return x,y,h*x+k*y
        def sub(x,y):
            return tuple(i-j for i,j in zip(x,y))
        fixed = sub(e,J(a,b-1))
        check(fixed[:2]==(0,1),"exact corrected prefix")
        for tail in (-2,0,3):
            z = (0,1,tail)
            delta = sub(e,z)
            check(sub(fixed,z)==sub(delta,J(*delta[:2])),"recovery error identity")
            corrected += 1
    print("760 descent, shifted slots, geometric sums, error majorants, prefix corrections:",
          compat,slots,sums,estimates,corrected)


# Section 20. Precision of selectors, digit expansion and coupled projector recurrences.
def projectors_760():
    from math import comb

    def valuation(a, p):
        k = 0
        while a and a % p == 0:
            k += 1
            a //= p
        return k

    counts = dict(selector=0, valuation=0, digit=0, states=0, geometric=0, fixed=0, coupled=0)
    for p in (2, 3, 5, 7, 11):
        for k in range(1, 10):
            N = p**k
            for j in range(1, min(N + 1, 95)):
                check(valuation(comb(N, j), p) == k - valuation(j, p), "binomial")
                counts["valuation"] += 1
        for n in range(1, 13):
            M = p**n
            for t, z in product(range(-12, 13), (0, 1)):
                x = p*t + z
                y = sum(comb(2*n-1, j)*x**j*(1-x)**(2*n-1-j) for j in range(n, 2*n))
                check((y-z) % M == 0, "interval selector")
                counts["selector"] += 1
            # (pending errors, number of counted factors, steps). Explore all successor types.
            states = {(1, 1, 0)}
            seen = set()
            while states:
                r, c, h = state = states.pop()
                if state in seen:
                    continue
                seen.add(state)
                check(h <= 1+p*n and 0 <= r <= c, "digit expansion tree")
                if r and c < n:
                    states.add((r-1, c, h+1))
                    for j in range(1, p+1):
                        states.add((r-1+j, c-1+j+(j == 1), h+1))
            counts["states"] += len(seen)
            for a, b in product(range(-5, 6), repeat=2):
                # W_R=<e_1>, V=<(1,pa)>, J=(1,pa)^t (1-pab,b), r=(1,0).
                e = p*a*b
                inv = sum(e**k for k in range(n))
                check((inv*(1-p*a*b)-1) % M == 0, "short restriction")
                counts["geometric"] += 1
        for x, a, b in product(range(-5, 6), repeat=3):
            err = (x+p*b)**p - (x**p+p*a)
            rhs = x**p - (x**p+p*a) + sum(comb(p, j)*x**(p-j)*(p*b)**j for j in range(1, p+1))
            check(err == rhs and err % p == 0, "digit identity")
            counts["digit"] += 1

    # Augmented pairs are stored as four row-major matrix entries plus their augmentation.
    def add(X, Y, sign=1):
        return tuple(a+sign*b for a, b in zip(X, Y, strict=True))

    def diff(X, Y):
        return add(X, Y, -1)

    def mul(X, Y):
        a, b, c, d = X[:4]
        e, f, g, h = Y[:4]
        return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

    def sigma(P, X):
        Q = diff((1, 0, 0, 1), P)
        return add(tuple(X[-1]*a for a in P), mul(mul(P, X), Q)) + (X[-1],)

    def is_clear(M, X):
        return all(F(M*a).denominator == 1 for a in X)

    for i, j in product(range(-8, 9), repeat=2):
        P, X = (1, F(i, 5), 0, 0), (1, F(j, 7), 0, 0, 1)
        check(sigma(P, X) == X, "distinct kernels")
        counts["fixed"] += 1
    for d, u in product((2, 3, 5, 6), range(1, 7)):
        A = lambda n: n*n+1
        Y, Z = (0, 0, 0, 0, 1), (0, 0, 0, 0, 0)
        H = (1, u, u-1, 2)
        for n in range(7):
            P = tuple(F(a, d**A(n)) for a in (n+1, u, u*n-1, -u))
            if n:
                H = add(H, tuple(d**(n+4*A(n))*a for a in (n, u-n, 1, 2*u)))
                dy = diff(sigma(P, Z), sigma(oldP, Z))
                dz = diff(sigma(H, Y), sigma(oldH, Y))
                Y, Z = add(Y, dy), add(Z, dz)
            w, t = diff(sigma(H, Y), Z), diff(Y, sigma(P, Z))
            G, J = sigma(P, w), sigma(H, t)
            if n:
                check(diff(w, oldw) == sigma(H, dy), "Delta w")
                check(diff(oldt, t) == sigma(P, dz), "Delta t")
            check(Y[-1] == G[-1] == J[-1] == 1 and Z[-1] == 0, "augmentation")
            check(all(is_clear(1, B) for B in (Z, t, J)), "integrality of auxiliary terms")
            check(is_clear(d**(2*A(n)), Y) and is_clear(d**(4*A(n)), G), "denominator")
            HY, PZ = sigma(H, Y), sigma(P, Z)
            check(diff(G, J) == add(diff(sigma(P, HY), HY), diff(sigma(H, PZ), PZ)), "G-J")
            oldP, oldH, oldw, oldt = P, H, w, t
            counts["coupled"] += 1
    print("Section 20", counts)


# Sections 21-22. Finite split diagrams, rank projections and box differences.
def factor_760():
    counts = dict(covers=0, mark=0, boxes=0, transport=0, scales=0, lift=0)
    # Noncanonical splittings U_j <- V of the residual calculation on a disjoint cover.
    for size in range(1, 7):
        for v in product(range(-1, 2), repeat=size+1):
            parts = []
            for j in range(1, len(v)):
                h = (sum((i+j)*x for i, x in enumerate(v)),) + tuple(x if i == j else 0 for i, x in enumerate(v[1:], 1))
                parts.append(h)
            remainder = tuple(x-sum(z) for x, z in zip(v, zip(*parts), strict=True))
            check(not any(remainder[1:]), "intersection of complements")
            parts[0] = tuple(x+y for x, y in zip(parts[0], remainder))
            check(tuple(map(sum, zip(*parts))) == v, "residual correction")
            counts["covers"] += 1

    # F(p)=(p,ap), G(x,y)=z^H x + y - ax.  A marker retains the low coefficients.
    for n in range(2, 9):
        for H, a, m in product(range(1, n//2+1), range(-2, 3), (4, 7, 9)):
            def forward(p):
                return p, [(a*t) % m for t in p]

            def back(pair):
                x, y = pair
                z = [0]*H + list(x)
                for i in range(n):
                    z[i] = (z[i]+y[i]-a*x[i]) % m
                return z

            def project(pair):
                token = back(pair)[H:2*H]
                corrected = [u+v[H:] for u, v in zip(forward(token), pair)]
                shifted = back(corrected)
                check(not any(shifted[:H]), "corrected prefix")
                return forward(shifted[H:])

            for seed in range(30):
                x = [(seed*i+i*i+3) % m for i in range(n)]
                y = [(i-seed*seed+seed) % m for i in range(n)]
                check(back(forward(x)) == [0]*H + x, "G F = shift")
                check(project(forward(x)) == forward(x), "image fixed")
                out = project((x, y))
                check(project(out) == out, "idempotence")
                counts["mark"] += 1

    def energy(v):
        return v[0]**2 + (v[0]-v[1])**2

    def add(v, w, factor=1):
        return tuple(x+factor*y for x, y in zip(v, w))

    # determinant at two free axes before and after removing S
    for a, b, i, j in product(range(-4, 5), range(-3, 4), range(1, 6), range(1, 6)):
        mi, mj = F(i, 7), F(j, 8)
        p, s, pad = (a, b), (mi, mj), (F(a, 5), F(b, 6))
        delta = a*b-energy(p)-((a-mi)*(b-mj)-energy(add(p, s, -1)))
        expansion = mi*b + mj*a - mi*mj - energy(p) + energy(add(p, s, -1))
        check(delta == expansion, "box difference")
        r = add(p, pad)
        mixed = energy(add(r, s, -1))-energy(r)-energy(add(p, s, -1))+energy(p)
        check(mixed == energy(add(pad, s, -1))-energy(pad)-energy(s), "packet cancellation")
        check(mixed**2 <= 4*energy(s)*energy(pad), "mixed energy bound")
        counts["boxes"] += 1
        for nu in (F(-3, 2), F(5, 7), F(0)):
            check(mi*(b+nu)+mj*(a-nu)-mi*b-mj*a == (mi-mj)*nu, "mean shift signs")
            counts["transport"] += 1

    # Sample dyadic scales (base 2 in place of the exponential base).
    for r, a, b in product(range(3, 13), range(1, 5), (F(1), F(3, 2), F(9, 5))):
        eps = F(1, 2**((a+2)*r))
        h = eps**100
        mass = h * eps**4
        N = round(b/(mass*(1+eps)))
        w = b/N
        check(abs(w/mass-(1+eps)) <= 2*mass, "wire rounding")
        check(mass*eps/2 <= w-mass <= 2*mass*eps, "empty-axis margin")
        check(2**(a*r)*N*mass*eps <= b*F(1, 2**(2*r)), "repeated loss")
        check(h**9 <= (mass*eps)**5, "energy dominated by loss")
        counts["scales"] += 1

    # S=X and P=Y^L. R retains the first k coefficients of Y in a lift's X-part.
    for L in range(2, 9):
        for H, seed in product(range(1, L+1), range(23)):
            k = L-H+1
            s = [i+seed for i in range(L)]
            u = [(i*i+seed*seed) % 11 for i in range(k)]
            target = [0]*H+s
            # Separate coefficients of 1 and X. Lift P*s to a=P*s+X*u.
            for j in range(4):
                changed = [x+j*(i+2) for i, x in enumerate(u)]
                lift = ([0]*L+s, changed+[0]*(2*L-k))
                q = lift[1][:L]
                correction = q[:k]+[0]*(2*L-k)
                corrected = (lift[0], [x-y for x, y in zip(lift[1], correction)])
                check(not any(corrected[0][:L-H]) and not any(corrected[1]), "lift correction")
                check(corrected[0][L-H:] == target, "restriction of extension")
                counts["lift"] += 1
    print("Sections 21-22", counts)


# Sections 23-24. Frobenius margins, finite return and the scaled triangular inverse.
def incidence_760():
    counts = dict(coset=0, slack=0, cap=0, return_bound=0, product=0, inverse=0)
    # Noncommuting labels with a normal inertia subgroup of order three in S_3.
    def compose(s, t):
        return tuple(s[i] for i in t)

    group = tuple(permutations(range(3)))
    inertia = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    for phi, c, g in product(group, repeat=3):
        for H in (inertia[:1], inertia):
            images = set()
            for sigma, tau in product(H, repeat=2):
                c1 = compose(sigma, c)
                c2 = compose(compose(phi, tau), c)
                b = compose(tuple(c1.index(i) for i in range(3)), g)
                result = compose(c2, b)
                expected = compose(compose(compose(phi, tau), tuple(sigma.index(i) for i in range(3))), g)
                check(result == expected, "triangle colors")
                images.add(result)
            check(images == {compose(compose(phi, h), g) for h in H}, "Frobenius coset")
            counts["coset"] += 1
    # Work in units of log p for h,epsilon,u. L and M are individual probability weights.
    for p, d, e, L, M in product((2, 3, 5, 7), (-3, -1, 1, 2, 5), (1, 3, 7), (F(1), F(1, 2), F(2, 5)), (F(1), F(1, 4), F(2, 3))):
        k = F(p)**(-d)
        h, eps = F(4, 5), F(1, 17)
        for S in (F(0), F(3, 7), F(11)):
            low = e*h*M+k*(S+e*h*L)
            need = e*(h-eps)*M+k*(S+e*(h-eps)*L)
            check(low-need == e*eps*(M+k*L) > 0, "weighted slack")
            counts["slack"] += 1
        for z in (1, 3, 10):
            u = F(z, 3)
            power = F(100*(1+z))
            result = (e*(h-eps)*power+e*u)/(e*power)
            check(result == h-eps+u/power <= h, "propagation cap")
            counts["cap"] += 1
    for p, a, b in product((2, 3, 5, 11, 17), range(1, 9), range(2, 52)):
        if a >= b:
            continue
        q = p
        while q*a < 4*b:
            q *= p
        check(q*a >= 4*b and (q//p)*a < 4*b, "Tate exponent")
        # log p > 1/2 and exp(x) <= 1/(1-x), x in [0,1).
        s = F(a, 16)
        check(2*s+(F(b, 4)+2*s)/q < a, "plateau thickness")
        check(F(20, 19)*b < F(6, 5)*b and F(6, 5)*F(10, 9)*b/q < a, "destination")
        counts["return_bound"] += 1
        for ell in (2, 3, 5, 7):
            if ell == p:
                continue
            for n in (1, 2, 3):
                M = ell**n
                for r in (1, ell+1, 3*ell+1):
                    check((pow(r, -1, M)*q*r-q) % M == 0, "two transports")
                    counts["product"] += 1

    def mul(A, B):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]

    def add(A, B):
        return [[x+y for x, y in zip(U, V)] for U, V in zip(A, B)]

    def scale(s, A):
        return [[s*x for x in U] for U in A]

    def diag(d):
        return [[x if i == j else 0 for i, x in enumerate(d)] for j in range(len(d))]

    for m, p, u, seed in product(range(1, 8), (2, 3, 5), range(4), range(7)):
        q = p**u
        I = diag([1]*m)
        D = [p**((i+seed) % (u+1)) for i in range(m)]
        J = diag([q//x for x in D])
        N = [[(seed+5*i-2*j) % 9-4 if i < j else 0 for j in range(m)] for i in range(m)]
        if seed & 1:
            N = list(map(list, zip(*N)))
        A = add(diag(D), N)
        res, power = scale(0, I), I
        step = scale(-1, mul(J, N))
        for j in range(m):
            res = add(res, scale(q**(m-1-j), mul(power, J)))
            power = mul(power, step)
        check(power == scale(0, I), "strict triangle")
        check(mul(A, res) == scale(q**m, I) == mul(res, A), "both orders")
        counts["inverse"] += 1
    print("Sections 23-24", counts)


# Sections 25-26. Interval, width and exact-sequence exercises in finite coordinate models.
def bands_760():
    counts = dict(separation=0, interval=0, summands=0, kernel=0, margins=0, seeds=0, dual=0)
    for N in range(1, 13):
        for t in (F(1, 9), F(3, 17), F(1, 4), F(2, 5)):
            parts = [t*(1-t)**j for j in range(N)]
            check(sum(parts)+(1-t)**N == 1, "first-hit partition")
            counts["summands"] += 1
        for j in range(2**N):
            d, D = 1+F(j, 2**N), 1+F(j+1, 2**N)
            check(1 < D/d <= 1+F(1, 2**N), "auxiliary interval")
            counts["interval"] += 1
        eps = F(1, 2**N)
        for r, s in ((F(4, 5), F(1)), (F(1), F(6, 5)), (F(1, 40), F(11, 10))):
            x, y = r+eps, s/(1+eps)-eps
            if y < x:
                continue
            for i, j in product(range(11), repeat=2):
                w, ratio = (x*(10-i)+y*i)/10, 1+eps*j/10
                check(r < w*ratio < s and ratio >= 1, "inside cutoff band")
                counts["separation"] += 1
    # Coordinate pushout. A<B<C<D<E; F=A+(D-C)+(E-D), M=B+(D-C).
    for a, b, c, d in product(range(1, 4), repeat=4):
        B, C, D = a+b, a+b+c, a+b+c+d
        for j in range(D):
            inM = j < B or j >= C
            inC = j < C
            quotient = B <= j < C
            check((inM or inC) and (inM and inC) == (j < B), "pushout")
            check(inM == (not quotient), "retraction kernel")
            counts["kernel"] += 1
    for b, H in product((F(2, 5), F(1), F(31)), (F(1, 100), F(1, 8), F(4), F(47))):
        N = -((-6*b)//H)
        w = b/N
        L = 5*H
        for i in range(41):
            q = F(i, 240)*H
            low, up = (F(1, 3)-F(1, 100))*H, (F(1, 3)+F(1, 100))*H
            check(w <= H/6 < low and w+H <= 2*H, "short marker")
            check(low+L-H+q >= L-H+H/4 and up+L-H+q <= L, "return margins")
            counts["margins"] += 1
    # A, C are graphs with prescribed prefixes. Lift C by a shear into B.
    for m, k, t in product((4, 7, 9), range(-2, 3), range(1, 4)):
        def combine(a, z):
            y = (k*z % m, (k+1)*z % m)
            x = (a-y[0]) % m
            return (a % m, (y[1]+t*x) % m, z % m, (t+1)*z % m)
        for a, z in product(range(m), repeat=2):
            b = combine(a, z)
            check(b[::2] == (a, z) and b[2:] == (z, (t+1)*z % m), "prefix, projection")
            check(combine(a, 0) == (a, (t*a) % m, 0, 0), "kernel inclusion")
            check(combine(*b[::2]) == b, "sequence seed")
            counts["seeds"] += 1
    # B=A+C. A splitting of B -> C with arbitrary A-valued component cancels after restriction.
    for a, c, k in product(range(1, 6), range(1, 5), range(-4, 5)):
        x = [2*i-3 for i in range(a)]
        for j in range(a+c):
            v = [int(i == j) for i in range(a+c)]
            cv = v[a:]
            y = [[(i+l+k)*sum(cv) for l in range(a)] + [t*z for z in cv] for i, t in enumerate(x)]
            diff = [[t*z-r for z, r in zip(v, row)] for t, row in zip(x, y)]
            check(not any(any(row[a:]) for row in diff), "subwire")
            contraction = sum(row[i] for i, row in enumerate(diff))
            if j < a:
                check(contraction == x[j], "dual restriction")
            counts["dual"] += 1
    print("Sections 25-26", counts)


# Sections 27-28. Integral bands, walks and local actions.
def separation_packing_760():
    counts = dict.fromkeys(("pairs", "lengths", "denominators", "slots", "walks",
                            "edges", "forced", "actions", "periods"), 0)

    # Sec. 27. Exact half-open cell integration, compared with lengths of
    # inverse images and an enumeration of truncated cyclic multiplicities.
    def overlap(a, b, c, d, p):
        cuts = {F(a), F(b)}
        powers = []
        n = p
        while n*a < d:
            powers.append(n)
            for x in (F(c, n), F(d, n)):
                if a < x < b:
                    cuts.add(x)
            n *= p
        cells = sorted(cuts)
        tally = {}
        for l, r in zip(cells, cells[1:]):
            h = sum(c <= l*x < d for x in powers)
            check(h == sum(c <= ((l+r)/2)*x < d for x in powers), "half-open cells")
            tally[h] = tally.get(h, F(0)) + r-l
        length = sum(max(0, min(b, F(d, n))-max(a, F(c, n))) for n in powers)
        check(sum(s*f for s, f in tally.items()) == length, "sum of overlaps")
        peak = max(tally, default=0)
        prev = 0
        for k in range(1, peak+2):
            y = sum(min(k, s)*f for s, f in tally.items())
            check((y > prev) == (k <= peak), "minimal exponent")
            check(y-prev == sum(f for s, f in tally.items() if s >= k), "truncated increments")
            prev = y
            counts["lengths"] += 1
        check(prev == length, "last reduction")
        return peak, length

    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    check(overlap(1, 2, 2, 3, 2) == (1, F(1, 2)), "adjacent intervals")
    check(all(overlap(1, 2, 2, 3, p) == (0, 0) for p in primes[1:]), "endpoints")
    for a, width, gap, high in product(range(1, 7), (1, 2, 3), (0, 1, 2, 3), (1, 2, 4, 13)):
        b, c = a+width, a+width+gap
        d = c+high
        full = truncated = 1
        for p in primes:
            s, _ = overlap(a, b, c, d, p)
            sub, _ = overlap(a, b, c+high//2, d, p)
            full *= p**s
            truncated *= p**sub
            if d <= 2*a:
                check(s == 0, "integral band")
            counts["pairs"] += 1
        check(full % truncated == 0, "subinterval divisor")
        counts["denominators"] += 1
    # Restriction to k and multiplication by p^s in a cyclic slot.
    for p in (2, 3, 5):
        for k, s in product(range(1, 6), range(6)):
            size = p**k
            images = {p**s*x % size for x in range(size)}
            check(size == len(images)*p**min(k, s), "cyclic quotient")
            counts["slots"] += 1

    # Sec. 28. Recover a flipped source from the target and its color alone.
    def path(bits, N, M):
        y = [0]
        for bit in bits:
            y.append(y[-1]+N*bit-M)
        return y

    def selected(bits, N, M):
        y = path(bits, N, M)
        r = min(y)
        if y[-1]-r < M:
            return ()
        return tuple((h, max(i for i in range(len(bits)) if y[i] <= h < y[i+1]))
                     for h in range(r, r+M))

    example = (0, 1, 0, 1, 0, 1)
    check(selected(example, 3, 1) == ((-1, 1),), "figure source")
    check(path((0, 0)+example[2:], 3, 1) == [0, -1, -2, -3, -1, -2, 0], "figure target")
    for N, M in product(range(2, 8), range(1, 7)):
        if M >= N:
            continue
        for m in (1, 2, 3):
            k = m*(m+1)//2
            used = set()
            colors = {}
            for bits in product((0, 1), repeat=k):
                y = path(bits, N, M)
                r = min(y)
                choices = selected(bits, N, M)
                check(len(choices) == M*int(y[-1] >= r+M), "source columns")
                cols = set()
                for h, z in choices:
                    color = h % N
                    target = bits[:z]+(0,)+bits[z+1:]
                    v = path(target, N, M)
                    low = min(v)
                    check(h+1-N <= low <= h-M, "target minimum")
                    levels = [i for i in range(low+M, low+N) if i % N == color]
                    check(levels == [h], "unique level")
                    recovered = next(i for i in range(k) if v[i+1] <= levels[0]-M)
                    check(recovered == z and bits[z], "recover flip")
                    for end in (bits, target):
                        check((end, color) not in used, "vertex-disjoint color")
                        used.add((end, color))
                        colors[end, color] = z
                    cols.add(h-r)
                    counts["edges"] += 1
                check(cols == set(range(len(choices))), "partial isometry")
                if y[-1] >= r+M*(m+2):
                    for z in range(k+m+1):
                        forced = tuple(1 if i == z else s for i, s in enumerate(bits))
                        for tail in product((0, 1), repeat=m+1):
                            extended = forced+tuple(1 if i+k == z else s for i, s in enumerate(tail))
                            check(selected(extended, N, M) == selected(forced, N, M),
                                  "stability of forced rises")
                            counts["forced"] += 1
                counts["walks"] += 1
            # For non-diagonal local actions, both endpoints must choose
            # the same input support, independently of the bit on that support.
            for (bits, color), z in colors.items():
                mate = bits[:z]+(1-bits[z],)+bits[z+1:]
                check(colors[mate, color] == z, "common coordinate")
                f, g = ((z, 1), (2, -1)), ((3, 0), (1, z+1))
                prod2 = [[sum(f[i][l]*g[l][j] for l in (0, 1)) for j in (0, 1)]
                         for i in (0, 1)]
                for right in (bits, mate):
                    got = sum(f[bits[z]][mid[z]]*g[mid[z]][right[z]] for mid in (bits, mate))
                    check(got == prod2[bits[z]][right[z]], "entry product")
                    counts["actions"] += 1
        if N > 2 and gcd(N, M) == 1:
            residues = [N*((M*j+N-1)//N)-M*j for j in range(1, N+1)]
            check(sorted(residues) == list(range(N)) and 2*sum(residues) == N*(N-1),
                  "sharp ratio period")
            check(M*(1-F(M, N)) <= F(N, 4) < F(N-1, 2), "group loss")
            counts["periods"] += 1
    print("Sections 27-28", counts)


# Sections 29-30. Filtration, split squares and flags in finite polynomial models.
def jet_quotients_760():
    counts = dict.fromkeys(("chains", "lifts", "squares", "layers", "extensions",
                            "noninjective", "shifted", "shortened"), 0)

    # Vectors are coefficient lists in ascending powers of T. The interval
    # equation is T. The two weights are j and j+1 in either sign.
    def mul_t(x, power):
        return (0,)*power+x

    for j, depth in product((-1, 0), range(1, 6)):
        for wt in (j, j+1):
            d = wt-j
            for x in product(range(2), repeat=depth):
                ax = mul_t(x, 1-d)
                bax = mul_t(ax, d)
                check(bax == mul_t(x, 1) and bax[1:] == x, "r_H b a")
                counts["chains"] += 1
            first = set()
            for y in product(range(2), repeat=depth+1-d):
                by = mul_t(y, d)
                aby = mul_t(by, 1-d)
                check(aby == mul_t(y, 1) and aby[1:] == y, "r_L a(Z) b")
                check((by[0] == 0) == (d == 1 or y[0] == 0), "first jet")
                first.add(by[0])
                counts["chains"] += 1
            check(first == ({0, 1} if wt == j else {0}), "intermediate quotient")
    for p, slope, w in product((2, 3, 5), range(6), range(1, 5)):
        # A split extension in coordinates (positive, unit) with a shear.
        def s(t):
            return slope*t % p, t
        for x, t in product(range(p), repeat=2):
            y = ((mul_t((x,), w)[0]+slope*t) % p, t)
            check(y == s(t) and y[1] == t, "unit projection")
            dual = (x, (-slope*x) % p)
            check(sum(a*b for a, b in zip(dual, y)) % p == 0, "dual annihilator")
            kernel = {b for b in range(p) if (slope*x+b) % p == 0}
            check(kernel == {dual[1]}, "dual quotient is bijective on the kernel")
            counts["lifts"] += 1
    # The two high sections overlap precisely on the common interval.
    for n, l, r in product(range(1, 5), range(1, 4), range(1, 4)):
        left, right = set(range(-l, n)), set(range(n+r))
        check(left & right == set(range(n)), "square kernel")
        check(left | right == set(range(-l, n+r)), "square surjection")
        for i in left | right:
            x = int(i in left)
            y = x-1
            check(x-y == 1 and (not y or i in right), "square section")
            counts["squares"] += 1

    # The weight-d coordinate in A(a) maps to T^d in A(c).
    for w in range(1, 8):
        for d in range(w+1):
            relations = set().union(*(set(range(j, w+1)) for j in range(d, w+1)))
            check(set(range(w+1))-relations == set(range(d)), "flag relations")
            counts["layers"] += 1
            for m in range(1, 8):
                # U_m has m+d monomials, its quotient has d, and T^(w+m)
                # kills it. Test the split sequence and all shortenings.
                image = {i+d for i in range(m)}
                quotient = set(range(d))
                check(not image & quotient and image | quotient == set(range(m+d)), "U_m")
                check(m+d <= w+m, "annihilator")
                counts["extensions"] += 1
                restricted = {i+d for i in range(m) if i+d < m}
                check(m-len(restricted) == min(m, d), "thickened kernel")
                counts["noninjective"] += int(len(restricted) < m)
                for j in range(d, w+1):
                    for i in range(m):
                        preimage = i+j-d
                        via_u = i+j if i+j < m+d else None
                        check(via_u == (preimage+d if preimage < m else None), "factorization")
                        check((via_u if via_u is not None and via_u < m else None)
                              == (i+j if i+j < m else None), "flag after increase")
                        counts["shifted"] += 1
                        for q in range(1, m+1):
                            u_short = via_u if via_u is not None and via_u < q+d else None
                            short_u = i+j if i < q and i+j < q+d else None
                            check(u_short == short_u, "shortening")
                            counts["shortened"] += 1
    print("Sections 29-30", counts)


# Section 31. Horizontal columns, depth windows, block lengths and denominators.
def horizontal_lifts_760():
    from math import ceil
    count = dict(signs=0, polynomials=0, splittings=0, guards=0, gaps=0, exponents=0)
    for p,d,z,x,y,i in product((2,3,5),range(1,5),(-3,1,4),range(-3,4),range(-3,4),(-2,1,3)):
        q=p**d
        if q<4:
            continue
        # l=1 and j_B=j_R=1, with the same incidence term in both rows.
        b,r=q*z*x-i*y,z*x-i*y
        check((b-q*r)==(q-1)*i*y and F(b-q*r,(q-1)*i)==y,"31.3")
        count["signs"]+=1
    def mm(x,y):
        return tuple(sum(x[i*2+k]*y[k*2+j] for k in range(2)) for i,j in product(range(2),repeat=2))
    I=(1,0,0,1)
    for a,b,c in product((F(1,2),F(1,5),-2,3),(-4,0,1,2),(F(1,7),-2,3)):
        def poly(x):
            f=lambda z:(z-a)*(z-c)
            return f(x)*(F(1-x,f(0))+F(x,f(1)))
        check(poly(0)==poly(1)==1,"unit lift at 0,1")
        s=(a,b,0,c)
        def shift(z):
            return tuple(u-z*v for u,v in zip(s,I))
        f_s=mm(shift(a),shift(c))
        # Repeated roots and non-diagonalizable examples are included.
        factor=tuple(F(v-u,a*c)+F(u,(1-a)*(1-c)) for u,v in zip(s,I))
        check(f_s==(0,)*4 and mm(f_s,factor)==(0,)*4,"polynomial on a grade")
        count["polynomials"]+=1
    # X_- -> X -> X_+ are the coordinate inclusions in ranks 1,2,3.
    # f_+(x,y,z)=(x+u*y+v*z,z), R(x,z)=(x-v*z,0,z).
    for u,v,x,y in product(range(-3,4),repeat=4):
        f=lambda a,b:(a+u*b,0)
        check(f(x,0)==(x,0),"L f i")
        t=f(x-v*y,0)
        check((x-t[0],y-t[1])==(v*y,y),"error factors through last coordinate")
        count["splittings"]+=1
    for k,m,c,r in product(range(1,7),range(1,5),range(0,7),(0,1,11)):
        g=2*k+m
        h=ceil(F((g+1)*c,m))+r+1
        inc=g*(h-c)
        check(F(inc,g)+c==h and F(inc-c,k)>=2*h,"two guard slopes")
        count["guards"]+=1
    for ell,v in product((2,3,5),range(5)):
        length=[0]
        for j in range(1,7):
            n=ell**j
            both=sum(1 for x in range(n) if (ell**v*x)%n==0)
            length.append(2*(j-min(j,v)))
            check(n*n==both**2*ell**length[j],"graph gap by intersection")
            for i in range(1,j+1):
                check((j//i)*length[i]<=length[j],"full blocks of graph gap")
                count["gaps"]+=1
    for p,k,w,s,c in product((2,3,5),(2,8,17),(1,2,5),range(63),(1,3,8,64)):
        t=F(s,c)
        def degree(a):
            d=1
            while p**d<4*k*(1+a):
                d+=1
            return d
        d=degree(t)
        check(d==1 or p**(d-1)<4*k*(1+t)<=p**d,"least positive exponent")
        D=16*w*(degree(0)+1)
        check(w*d*ceil(16*t)<=D*ceil((1+t)**2),"sample quadratic allowance")
        count["exponents"]+=1
    print("Section 31",count)


# Sections 32-33. Two auxiliary primes, pole transfer, nested bands and the color of a path.
def check_star_maps_760():
    count=dict(reserves=0, bands=0, two_primes=0, negative=0, positive=0, colors=0, fibers=0)
    # In a scalar integer model, u_s = v_s = s^h, with product s^(2h).
    # Read y on a band of coprime modulus, then split it using p and q.
    for p,q,h,k in product((2,3,5),(2,3,5),range(1,4),range(1,4)):
        if p==q:
            continue
        P,Q=p**h,q**k
        for cost in range(7):
            D=cost+3*max(h,k)
            check(D-h-2*k>=cost and D-k>=cost,"reserves of the two prime maps")
            count["reserves"]+=1
        # P,Q correspond to H_p,H_q. The band modulus avoids both.
        band=7**6
        check(2*P*80<band,"band is long enough for centered representatives")
        for y in range(-80,81):
            t=P*y % band
            lift=(t+band//2)%band-band//2
            check(lift==P*y,"finite band recovers the p input")
            ymod=lift*pow(P,-1,Q*Q)%(Q*Q)
            a=ymod*pow(P,-1,Q*Q)%(Q*Q)
            rem=y-P*a
            check(rem%(Q*Q)==0,"second band remainder")
            t1=rem*pow(Q*Q,-1,band)%band
            y1=(t1+band//2)%band-band//2
            check(y1*Q*Q==rem,"second recovery")
            b=Q*y1
            check(P*a+Q*b==y,"v_p a + v_q b")
            count["two_primes"]+=1
    # The e^delta on the edge are modeled by positive rational numbers.
    ratios=tuple(F(x,y) for x,y in ((1,4),(1,2),(2,3),(1,1),(5,4),(3,1),(5,1)))
    for left,right,c,a,extra in product(ratios,ratios,range(4),range(-48,33),(0,1,3)):
        if left>right or a==0:
            continue
        ds=[r for r in ratios if left<=r<=right]
        C=right*c+1
        m=max(r*a for r in ds)
        target=m+C+extra
        if a<0:
            check(m==left*a,"negative pole at minimum delta")
            if target<0:
                for r in ds:
                    check(-a>=(-target+C)/r>=-target/r+c,"reverse guard for negative poles")
                count["negative"]+=1
        if a>0:
            check(m==right*a and all(target>=r*a+C for r in ds),"positive pole guard")
            count["positive"]+=1
    # B[k,m) -> B[k,l) is projection. Its kernel is the copy of B[l,m).
    for k,l,m in product(range(-4,4),repeat=3):
        if k<=l<=m:
            big=set(product((0,1),repeat=m-k))
            kernel={x for x in big if not any(x[:l-k])}
            image={(0,)*(l-k)+x for x in product((0,1),repeat=m-l)}
            check(kernel==image and len({x[:l-k] for x in big})==2**(l-k),"half-open band sequence")
            count["bands"]+=1
    # A nonidentity integral involution. Negative powers coincide with positive ones.
    for u in range(-4,5):
        def act(e,v):
            x,y=v
            return (x+u*y,-y) if e%2 else v
        for a,b,c in product((0,1),repeat=3):
            for v in product(range(-2,3),repeat=2):
                t=act(c-b,act(b-a,v))
                check(t==act(c-a,v)==act((1-c)-(1-a),v),"successive root changes and joint flip")
                count["colors"]+=1
    # Disjoint coordinate cuts B,C give a Cartesian square over the common part A.
    for a,b,c in product(range(3),repeat=3):
        bit=lambda k:list(product((0,1),repeat=k))
        lhs={(z[:a+b],z[:a]+z[a+b:]) for z in bit(a+b+c)}
        rhs={(x,y) for x in bit(a+b) for y in bit(a+c) if x[:a]==y[:a]}
        check(lhs==rhs and len(lhs)==2**(a+b+c),"fiber product of restrictions")
        count["fibers"]+=1
    print("Sections 32-33",count)


# Sections 34-35. Band dimensions, rectangle margins, signed contractions of local simplices.
def star_sections_and_windows():
    from itertools import combinations
    counts=dict(rectangles=0,dimensions=0,bounds=0,contractions=0,grid=0)
    for m,c0,c1,M,c in product(range(6),range(4),range(4),range(4),(F(1,3),1,3)):
        D=(c0+2*c1)*m
        for v,w in product(range(c1*m+1),repeat=2):
            R=M*c+D
            check(R-v-w>=M*c+c0*m,"two pole subtractions")
            counts["rectangles"]+=1
    # Use additive dimensions as exact fractions, including zero length.
    for b,d,L,leaf,other in product((1,3,5),range(1,4),range(9),((),(1,),(2,3)),((),(0,),(4,),(2,4))):
        dim=lambda t:d*F(t,b)*prod(F(x,b) for x in leaf)*prod(F(x,b) for x in other)
        check(all(dim(L)==dim(h)+dim(L-h) for h in range(L+1)),"band subdivision")
        check(dim(L)==d*F(L*prod(leaf)*prod(other),b**(1+len(leaf)+len(other))),"normalization")
        counts["dimensions"]+=1
        if leaf or other:
            continue
        for M,c in product(range(4),(F(1,4),F(3,2),2)):
            R=M*c+10
            for u,v in product((-1,0,1),repeat=2):
                hi,lo=d*F(R+L+u*M*c,b),d*F(R+v*M*c,b)
                check(abs(hi-lo-dim(L))<=2*d*F(M*c,b),"finite band error")
                counts["bounds"]+=1
    # Each sector is subordinate to a fixed cover member. Test the augmented
    # Cech differential on every integral basis cochain, including degree -1.
    def faces(vertices,n):
        return list(combinations(vertices,n)) if n>=0 else []
    def delta(x,A):
        return sum((-1)**i*x.get(A[:i]+A[i+1:],0) for i in range(len(A)))
    def contract(x,A,u):
        if u in A:
            return 0
        return (-1)**sum(v<u for v in A)*x.get(tuple(sorted((u,)+A)),0)
    for n in range(1,7):
        V=tuple(range(n))
        for u,m in product(V,range(n+1)):
            for B in faces(V,m):
                x={B:1}
                hx={A:contract(x,A,u) for A in faces(V,m-1)}
                dx={A:delta(x,A) for A in faces(V,m+1)}
                for A in faces(V,m):
                    check(delta(hx,A)+contract(dx,A,u)==x.get(A,0),"d h + h d")
                    counts["contractions"]+=1
                check(all(delta(dx,A)==0 for A in faces(V,m+2)),"d squared")
    for n in range(4):
        for point in product((F(i,8) for i in range(-8,9)),repeat=n):
            N=prod(sum(abs(x-j)<F(3,4) for j in range(-2,3)) for x in point)
            check(1<=N<=2**n,"grid overlap bound")
            counts["grid"]+=1
    print("Sections 34-35",counts)


# Section 36. Compensation kernel, projection width, parity correction, and divided differences.
def time_multipliers_760():
    from math import floor,ceil
    counts=dict(derivative=0,integer=0,tail=0,width=0,parity=0,divdiff=0)
    # Recover d/dt with x=exp(t) by differentiating every polynomial term.
    for den in (1,2,3,5,7,13):
        for num in range(1,31*den):
            x=F(num,den)
            m=floor(x)
            closed=F(m*(m+1),x**4)*(x-m)*(1-x+m)
            direct=0
            for j in range(1,m+1):
                v=F(j,x)
                term=-2*v**2*(1-v)*(1-2*v)/j
                direct+=term
                if x==j:
                    check(term==0 and v**2*(1-v)**2/j==0,"vanishing at a new summand")
                    counts["integer"]+=1
            check(direct==closed and closed>=0,"nonnegative compensation kernel")
            counts["derivative"]+=1
    check(F(1,2)-F(2,3)+F(1,4)==F(1,12),"integral of u(1-u)^2")
    for den,r in product((100,137,997,10000),range(2,1200)):
        d=F(1,den)
        x=F(r)
        b=1/(x*(1+d*x))
        small=min(1/x,1/(d*x*x))
        check(small/2<=b<=small,"comparison for psi=1")
        counts["tail"]+=1
    for r in range(300,700):
        # Work in units of one period. A column of width a projects to
        # an unwrapped arc of width a+4d before rounding to whole cells.
        d=F(3,r)
        a=F(1,ceil(4/d))
        for i in (0,1,2,19,ceil(4/d)-1):
            lo,hi=i*a-2*d,(i+1)*a+2*d
            arc=ceil(hi/a)*a-floor(lo/a)*a
            check(a<=d/4 and hi-lo<=4*d+d/4 and arc<=4*d+3*d/4,"rounded projection")
            check(floor(1/d)*d<=1,"independent copies")
            counts["width"]+=1
    for a,b in product((F(j,7) for j in range(-65,66)),repeat=2):
        eps=floor(a)-floor(b)-floor(a-b)
        parity=(floor(a)%2-floor(b)%2-floor(a-b)%2)%2
        check(eps in (0,1) and eps==parity,"absolute and relative parities")
        check(floor(a-b)<=a-b<floor(a-b)+1,"left endpoint")
        counts["parity"]+=1
    for s,t,j,v in product((F(-1,3),0,1,F(3,4)),(F(-1,3),0,1,F(5,2)),range(1,15),(-3,2)):
        q=sum(s**i*t**(j-1-i) for i in range(j))
        check(s**j*v-v*t**j==q*(s*v-v*t),"divided difference acting on a matrix entry")
        check(s!=t or q==j*t**(j-1),"diagonal value")
        counts["divdiff"]+=1
    print("Section 36",counts)


# Section 37. Tate multipliers, the separated window, and the two composites.
def tate_lifts_760():
    from decimal import Decimal as D, localcontext, ROUND_CEILING
    primes = (2, 3, 5, 7, 11)
    residues = windows = grids = depths = inverses = 0
    for p, ell, m, shift, c, chi in product(primes, primes, range(1, 5), range(-5, 6),
                                           (-11, -3, 2, 5), (-7, -2, 1, 3)):
        if p == ell or chi % ell == 0:
            continue
        mod = ell ** m
        k = pow(p, shift, mod)
        new = c * k * pow(chi * k, -1, mod)
        old = c * pow(chi, -1, mod)
        check((new - old) % mod == 0 and (k * pow(p, -shift, mod) - 1) % mod == 0,
              "37. cyclotomic factor and inverse color")
        residues += 1
    for M, s, signed, other in product((F(1, 7), 2, 8), (F(1, 11), 1, 5),
                                        range(-25, 26), range(-10, 11)):
        if abs(signed) < 10:
            continue
        v, w = s * F(signed, 10), s * F(other, 100)
        cut = s * F((1 if v > 0 else -1), 2)
        a, b = abs(v - cut), abs(w - cut)
        check(2 * a >= abs(v) and 5 * b >= 2 * s and
              max(M * abs(v) / a, M * s / b) <= M * F(5, 2), "37. separator")
        windows += 1
    with localcontext() as ctx:
        ctx.prec = 65
        for p, L, n, shift in product(primes, (1, 2, 4, 7, 12), (-5, 0, 11), range(-4, 5)):
            period = D(p).ln()
            m = int((D(L).exp() * period).to_integral_value(rounding=ROUND_CEILING))
            h = period / m
            check(h <= D(-L).exp() <= 2 * h, "37. mesh")
            ratio = ((n + shift * m) * h).exp() / (n * h).exp()
            check(abs(ratio / D(p) ** shift - 1) < D('1e-58'), "37. exponential bin")
            grids += 1
    for a, w in product(range(1, 22), range(1, 512)):
        if w <= a:
            continue
        k = ((w - 1) // a).bit_length()
        check(F(w, 2 ** k) <= a < F(w, 2 ** (k - 1)), "37. halving depth")
        depths += 1

    def mul(A, B):
        return tuple(sum(A[2*i+k] * B[2*k+j] for k in range(2))
                     for i, j in product(range(2), repeat=2))

    for x, y, H in product(range(-6, 7), range(-6, 7), (1, 2, 13, 35)):
        f, tq = (1, x, 0, 1), (1, 0, y, 1)
        tr = mul(f, tq)
        vr = tuple(H * a for a in (tr[3], -tr[1], -tr[2], tr[0]))
        v = mul(tq, vr)
        check(mul(f, v) == mul(v, f) == (H, 0, 0, H), "37. both composites")
        inverses += 1
    print("37. residues, separator pairs, approximate grids, depths, composites:",
          residues, windows, grids, depths, inverses)


# Sections 38–39. Finite tests for the path argument, depth signs and mixed products.
def depth_bounds_760():
    def share(v):
        return F(1, 8 * (1 + abs(v)) ** 2)

    def pos(x):
        return max(x, 0)

    def loss(i, j, a, K):
        return pos(pos(i) - F(pos(j)) / a) / K

    slopes = (F(1, 3), F(1, 2), F(1), F(3, 2), F(3))
    allocs = endpoints = mixed = tails = 0
    for r in (0, 1, 2, 4):
        for length in range(1, 6):
            # Relative to the allowance per word, before summing over words.
            weight = sum(prod(share(v) for v in vs)
                         for vs in product(range(-r, r + 1), repeat=length-1))
            check(weight == sum(share(v) for v in range(-r, r+1)) ** (length-1)
                  and 0 < weight <= 1, "38. sum of path allowances")
            allocs += (2*r+1) ** (length-1)
    for i, j, a, b in product(range(-15, 16), range(-15, 16), slopes, slopes):
        if b < a:
            continue
        v = pos(min(a*i, b*i) - j)
        y, x = max(j/a, j/b), min(a*i, b*i)
        check(min(a*y, b*y) == j and max(x/a, x/b) == i and
              pos(-j) <= b * pos(-i) + v and pos(pos(i) - pos(j)/a) <= v/a
              and pos(i-y) <= v/a, "39. inverse slope and all three bounds")
        endpoints += 1
    labels = ((F(1, 2), F(2)), (F(2), F(1, 3)), (F(3, 2), F(4, 3)), (F(1), F(1)))
    for (a, K), (b, L), i, v, j in product(labels, labels, range(-6, 7),
                                            range(-6, 7), range(-6, 7)):
        C = max(K, L/a)
        left = loss(i, v, a, K) + loss(v, j, b, L)
        right = loss(i, j, a*b, C)
        check(left >= right, "39. mixed product in order of application")
        neg = pos(-v)
        growth = 1 + 2*neg + 3*neg**2
        penalty = growth + neg
        check(-left + growth - penalty <= -right - neg, "39. internal penalty")
        mixed += 1
    for A, gap in product(range(1, 51), range(1, 120)):
        M = 4*A*A
        m = M + gap
        check(2*A - F(m, A) <= -F(m, M), "39. positive depth decay")
        tails += 1
    print("38-39. finite paths, signed slope tests, mixed weights, tail tests:",
          allocs, endpoints, mixed, tails)


# Sections 40–41. Signed leaf maps, two-column totalization, excess boxes and shifted filtrations.
def leaf_rows_760():
    from collections import Counter
    from itertools import combinations

    def add(*xs):
        ans = Counter()
        for coeff, x in xs:
            for key, val in x.items():
                ans[key] += coeff * val
        return {k: v for k, v in ans.items() if v}

    def edge(j, mask, reverse=False):
        neighbors = mask >> (j+1) if reverse else mask & ((1 << j) - 1)
        return (-1) ** neighbors.bit_count()

    def differential(x):
        # Missing vertices index the homological degree. The last column
        # has differential -d and receives x-y from the first two summands.
        terms = Counter()
        for (col, mask), value in x.items():
            for j in range(mask.bit_length()):
                if mask & (1 << j):
                    terms[col, mask ^ (1 << j)] += (1 if col != 2 else -1) * edge(j, mask) * value
            if col != 2:
                terms[2, mask] += (1 if col == 0 else -1) * value
        return {k: v for k, v in terms.items() if v}

    def h(x):
        # A graded section depending on degree, not assumed to be a chain map.
        return {(c, mask): value * (2 * mask.bit_count() - c)
                for (col, mask), value in x.items() if col == 2 for c in (0, 1)}

    def retract(x):
        return add((1, x), (-1, differential(h(x))), (-1, h(differential(x))))

    def lift(x, j):
        return {(col, a | (1 << j)): edge(j, a) * v
                for (col, a), v in x.items() if a & (1 << j) == 0}

    def face_d(x, m):
        terms = Counter()
        for a, v in x.items():
            for j in range(m):
                if not a & (1 << j):
                    terms[a | (1 << j)] += edge(j, a, True) * v
        return {k: v for k, v in terms.items() if v}

    def volume(boxes):
        return sum((-1) ** (n-1) * prod(min(side) for side in zip(*choice))
                   for n in range(1, len(boxes)+1) for choice in combinations(boxes, n))

    cols = rows = faces = boxes = shifts = pairs = 0
    for m in range(1, 9):
        for a in range(1 << m):
            diag = {(0, a): 1, (1, a): 1}
            check(retract(diag) == diag, "40. diagonal")
            for col in range(3):
                x = {(col, a): 1}
                y = retract(x)
                check(not differential(differential(x)), "40. two-column square")
                check(all(c != 2 and y.get((1-c, i)) == v for (c, i), v in y.items())
                      and retract(y) == y and differential(y) == retract(differential(x)),
                      "40. chain retraction")
                cols += 1
            for j in range(m):
                lhs = add((1, differential(lift(diag, j))), (1, lift(differential(diag), j)))
                check(lhs == diag, "40. identity leaf homotopy")
                rows += 1
            if a:
                check(not face_d(face_d({a: 1}, m), m), "41. decreasing order signs")
                faces += 1
        for offset in (1, 2, 3):
            # Include incomparable boxes; taking the down-closure preserves the union.
            sides = [tuple(F(3 + (i + j*offset) % 5, 3) for i in range(m))
                     for j in range(1, 5)]
            alt = sum((-1) ** (m - a.bit_count()) *
                      volume([tuple(t if a & (1 << i) else 1 for i, t in enumerate(box))
                              for box in sides]) for a in range(1 << m))
            expected = volume([tuple(t-1 for t in box) for box in sides])
            check(alt == expected, "40. alternating sum of box unions")
            boxes += 1
    check(face_d({1: 4, 2: 7}, 2) == {3: -3}, "41. difference x_i minus x_j")
    for b, c in product(product(range(-2, 3), repeat=2), repeat=2):
        def transition(block, x):
            return (0, 0, block[0]*x[0] + block[1]*x[1],
                    block[1]*x[0] - block[0]*x[1])
        for idx in range(4):
            unit = tuple(int(i == idx) for i in range(4))
            check(transition(c, transition(b, unit)) == (0, 0, 0, 0), "40. corrected transitions")
            pairs += 1
    for d in range(2, 16):
        for M, ct, h0 in product((2, 3, 7, 21), range(1, d+1), (500, 701)):
            level = h0 - M*ct
            check(level - (M-2) >= h0 - M*(ct+1) + 1 and
                  level + M*d + 1 >= h0 - M + 1 and (ct-1) + (d-ct) == d-1,
                  "41. shifted filtration and final degree")
            shifts += 1
    print("40-41. total generators, leaf operators, box unions, face signs, delays, compositions:",
          cols, rows, boxes, faces, shifts, pairs)


# Section 42. Physical units, inner/outer masses, degrees of signed trees and activation widths.
def box_units_760():
    def det(A):
        n = len(A)
        return sum((-1) ** sum(order[i] > order[j] for i in range(n) for j in range(i+1, n))
                   * prod(A[i][j] for i, j in enumerate(order)) for order in permutations(range(n)))

    units = sides = forests = sizes = jets = 0
    for scale, u, f, time, b in product((F(1, 9), F(1), F(5, 2)), range(1, 8), range(1, 16),
                                       (F(1, 8), F(2, 3), F(4)), range(1, 6)):
        # u denotes a displayed frequency; time is the exponential of an offset.
        physical, height = scale*u/2, scale*f/2
        check((physical < height) == (u < f) and (physical/time)*time == physical and
              (height > scale*b) == (f > 2*b), "42. units at center and leaf")
        units += 1
    for a, c, r, s in product(range(1, 9), range(2, 13), range(1, 10), range(2, 12)):
        if not (r < s and a*s < c*r):
            continue
        inner = r*(F(c, s) - F(a, r))
        outer = s*(F(c, r) - F(a, s))
        check(c-a-inner == F(c*(s-r), s) and outer-(c-a) == F(c*(s-r), r)
              and 0 < inner < c-a < outer, "42. mass from both sides")
        for q in (r, F(r+s, 2), s):
            check(F(a, s) <= F(a, q) <= F(a, r) < F(c, s) <= F(c, q) <= F(c, r),
                  "42. matching interval inclusions")
        sides += 1
    for p, q in ((1, 1), (1, 2), (2, 1), (1, 3), (2, 2), (3, 1)):
        n = p + q
        for weights in product((0, 1, 3), repeat=p*q):
            # On these bipartite graphs only K_2,2 can have a cycle.
            if p == q == 2 and all(weights):
                continue
            A = [[0]*n for _ in range(n)]
            for i in range(n):
                A[i][i] = (-1 if i < p else 1) * (i+1)
            for i, j in product(range(p), range(q)):
                A[i][p+j] = A[p+j][i] = weights[i*q+j]
            value = (-1)**p * det(A)
            check(value > 0, "42. signed forest determinant")
            if p == q == 1:
                check(value == abs(A[0][0]*A[1][1]) + weights[0]**2,
                      "42. two opposite axes")
            forests += 1
    for k, b, m in product(range(-80, 81), range(1, 10), range(10)):
        h = F(k, 3)
        inc = F(abs(k)+1, 3)
        hi, lo = max(h, F(0))*m/b, max(-h, F(0))*m/b
        check(hi-lo == h*m/b and (not hi or not lo) and
              (h >= 0 or (inc-(inc+h))*m/b == lo), "42. scalar sizes, including h=0")
        sizes += 1
    for scale, b, length, k, j in product((F(1, 7), F(1), F(11, 4)), range(1, 10),
                                           range(1, 12), range(1, 7), range(1, 7)):
        if j < k:
            continue
        h = scale*b - j*(scale*length/2)
        check((j*length < 2*b) == (h > 0) and (j*length == 2*b) == (h == 0)
              and (k*length <= 2*b or h < 0), "42. strict activation inequalities")
        jets += 1
    print("42. unit conversions, interval pairs, forests, scalar sizes, activation:",
          units, sides, forests, sizes, jets)


# Sections 43–44. Augmented face signs and contraction, strip projections and triangular inverses.
def augment_bands_760():
    from collections import Counter

    def index_sign(i, state):
        return (-1)**sum(x != -1 for x in state[i+1:])

    def act(state, i, val):
        return state[:i]+(val,)+state[i+1:]

    def differential(x):
        terms = Counter()
        for state, value in x.items():
            for i, a in enumerate(state):
                if a == -1:
                    terms[act(state, i, 0)] += index_sign(i, state) * value
        return {k: v for k, v in terms.items() if v}

    def contract(x):
        terms = Counter()
        for state, value in x.items():
            for i, a in enumerate(state):
                # 2 is held fixed on the coface. 1 spans the kernel of h_i.
                if a in (2, 1):
                    continue
                if a == 0:
                    terms[act(state, i, -1)] += index_sign(i, state)*value
                break
        return {k: v for k, v in terms.items() if v}

    states = projections = columns = inversions = restrictions = 0
    for n in range(1, 7):
        for state in product((-1, 0, 1, 2), repeat=n):
            x = {state: 1}
            lhs = Counter(differential(contract(x)))
            lhs.update(contract(differential(x)))
            lhs = {k: v for k, v in lhs.items() if v}
            keep = all(a in (1, 2) for a in state)
            degree = sum(a != -1 for a in state)-1
            check(not differential(differential(x)) and lhs == ({} if keep else x)
                  and (not keep or degree == n-1), "43. augmented contraction and last degree")
            states += 1
            projections += int(keep)
    for n in range(-150, 151):
        hits = [k for k in range(n-8, n+9) if n-k-1 <= F(29, 10) and n+1-k >= F(17, 10)]
        check(hits == [n-3, n-2, n-1], "43. closed strip meets three boxes")
        columns += 1

    def mat(h, f):
        return [[f(i, j) for j in range(h)] for i in range(h)]

    def mul(A, B):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*B)] for row in A]

    def invert(A):
        h = len(A)
        diag = mat(h, lambda i,j: F(i == j, A[i][i]))
        neg = mat(h, lambda i,j: -F(A[i][j], A[i][i]) if i > j else F(0))
        current, result = diag, diag
        for _ in range(1, h):
            current = mul(neg, current)
            result = mat(h, lambda i,j: result[i][j] + current[i][j])
        check(not any(map(any, mul(neg, current))), "44. nilpotence")
        return result
    for h, D, shift in product(range(1, 7), (1, 2, 3, 6), range(3)):
        A = mat(h, lambda i,j: (-1)**i*D if i == j else
                (1 if i == j+1 else (i*2+j+shift)%5-2) if i > j else 0)
        inv = invert(A)
        check(mul(A, inv) == mul(inv, A) == mat(h, lambda i,j: int(i == j))
              and all((D**h) % v.denominator == 0 for r in inv for v in r),
              "44. both inverses and the common denominator")
        inversions += 1
        for lo in range(h):
            for hi in range(lo+1, h+1):
                sub = [row[lo:hi] for row in A[lo:hi]]
                check(invert(sub) == [row[lo:hi] for row in inv[lo:hi]], "44. subinterval")
                restrictions += 1
    print("43-44. augmented generators, retained, columns, inverses, subintervals:",
          states, projections, columns, inversions, restrictions)


# Sections 45–46. Two-block shear, homotopy, descent and smooth windows.
def sheared_windows_760():
    def m(A,B):
        return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]

    def add(*args):
        return [[sum(c) for c in zip(*r)] for r in zip(*args)]

    def neg(X):
        return [[-v for v in r] for r in X]

    def eye(n):
        return [[int(i==j) for j in range(n)] for i in range(n)]

    def blk(A,B,C,D):
        return [r+s for r,s in zip(A+C,B+D)]

    I = eye(2)
    Z = [[0,0],[0,0]]
    g = blk(Z, I, Z, Z)
    d0 = blk(Z, Z, I, Z)
    zero = blk(Z, Z, Z, Z)
    one = eye(4)
    cases = unequal = closures = 0
    # Construct differentials in consecutive degrees, with nonconstant
    # two-dimensional residuals. Q_i=1-W_i, R_i=Q_i^{-1}.
    for a,b,c in product(range(-2,3),range(-2,3),range(1,4)):
        P = [[[a+i,b-i],[c+i*i,1-a*b]] for i in range(8)]
        W = [[[0, c+i],[0,0]] if i%2 else [[0,0],[c-i,0]] for i in range(8)]
        Q = [add(I,neg(w)) for w in W]
        R = [add(I,w) for w in W]
        U = [neg(m(m(Q[i+1],P[i]),R[i])) for i in range(7)]
        J = [neg(m(m(P[i+1],P[i]),R[i])) for i in range(7)]
        D = {}
        E = {}
        X = {}
        for i in range(1,7):
            check(m(Q[i],R[i])==m(R[i],Q[i])==I, "45. inverses")
            D[i] = blk(P[i],J[i-1],Q[i],U[i-1])
            before = blk(I,P[i-1],Z,I)
            after = blk(I,neg(P[i]),Z,I)
            E[i] = m(after,m(D[i],before))
            expected = blk(m(P[i],W[i]),m(add(J[i-1],neg(m(P[i],U[i-1]))),W[i-1]),
                           Q[i],m(U[i-1],W[i-1]))
            check(expected==E[i], "45. four blocks of shear")
            cases += 1
            unequal += (m(P[i],W[i])!=m(W[i],P[i]))
            if i>1:
                check(m(D[i],D[i-1])==m(E[i],E[i-1])==zero, "45. square zero")
                X[i] = add(one,neg(m(E[i-1],g)),neg(m(g,E[i])))
                delta = lambda j: add(E[j],neg(d0))
                check(X[i]==neg(add(m(delta(i-1),g),m(g,delta(i)))), "45. shift")
            if i>2:
                check(m(E[i-1],X[i-1])==m(X[i],E[i-1]), "45. chain map")
                closures += 1
    check(unequal>0, "45. sensitive to multiplication order")
    # A perturbed contraction D sends (a,b,c) to (u,1,v)*(1,-u-vw,w)(a,b,c).
    # L sends a to the second coordinate and g reverses that arrow.
    contractions = 0
    G = [[0,1,0],[0,0,0],[0,0,0]]
    for u,v,w in product(range(-3,4),repeat=3):

        d = m([[u],[1],[v]],[[1,-u-v*w,w]])
        t = add(eye(3),neg(m(d,G)),neg(m(G,d)))
        z = [[0]*3 for _ in range(3)]
        check(m(d,d)==m(G,G)==z and m(G,m(d,G))==G and m(t,t)==t and
              m(t,d)==m(d,t)==z and m(t,G)==m(G,t)==z and
              m(t,[[0],[0],[1]])==[[-w],[0],[1]], "45. perturbed projector")
        contractions += 1
    # Taylor lower bounds for nonnegative arguments, 1+x for -0.02.
    def lower(q):
        s = t = F(1)
        for i in range(1,10):
            t = t*q/i
            s += t
        return s
    widths = travels = 0
    for k in range(30):
        b = 10*4**k
        check(2+2*b<=4*b and 2+8*b/lower(F(9))<=b, "45. width descent")
        check(lower(F(398,100))*(b-1)>32*b and F(98,100)*(4*b-1)>2*b,
              "46. entire support at the two clipped endpoints")
        widths += 1
    for n in range(1,7):
        for jumps in product(range(5),repeat=n):
            offset = changes = 0
            moves = []
            for j in jumps:
                offset += j
                if offset>=4:
                    moves.append(offset)
                    changes += 1
                    offset = 0
            moves.append(offset)
            s = sum(jumps)
            check(sum(moves)==s and changes<=s//4 and
                  4*16**changes//4>=1 and (s<9 or 16**changes>=16),
                  "46. sum of advances and growth")
            if jumps==(3,3,3):
                check(moves==[6,3] and 16**changes//4==4, "46. tabulated example")
            travels += 1
    print("45-46. shears, noncommuting, chain maps, contractions, widths, walks:",
          cases, unequal, closures, contractions, widths, travels)


# Sections 47–48. Dyadic walls, Laurent prefixes and the rank on a split cube.
def dyadic_walls_760():
    from math import comb
    tests = neg = equal = changed = 0
    for j,k in product(range(-18,19), range(7)):
        xj = F(j,12)
        d = 2**k
        p = (j*d)//12
        check(p<=d*xj<p+1 and F(p,d)<=xj<F(p+1,d), "47. half-open bin")
        q = ((2*d)*j)//12
        for c,off in product((F(0),F(1,5),F(-3,7)), range(-5,6)):
            xi = c+xj+F(off,4*d)
            value = xi>c+F(p,d)
            next_value = xi>c+F(q,2*d)
            formula = sum(int(t<=d*xj<t+1 and xi>c+F(t,d)) for t in range(p-2,p+3))
            check(value==formula and value>=next_value>=(xi-xj>c), "47. comparison")
            check((value==next_value==(xi-xj>c)) or abs(xi-xj-c)<=F(1,d),
                  "47. discrepancy lies in the slab")
            if xi-xj==c:
                check(value==(p<d*xj), "47. strict test on the wall")
                equal += 1
            neg += int(xj<0 and d*xj!=p)
            changed += int(value!=next_value)
            tests += 1
    check(changed and neg and equal, "47. samples")
    # Check finite row cutoffs for both signs of i, including the kink at zero.
    prefixes = 0
    for a,b,p,h in product((F(1,4),F(1),F(2)),(F(2),F(5)),(0,2,7),range(-15,16)):
        upper = (h+p)//(a if h+p>=0 else b)
        for x in range(-40,110):
            check((min(a*x,b*x)-p<=h)==(x<=upper), "48. finite prefix")
            prefixes += 1
    # The order of two scalar depth slopes determines the accumulated loss.
    propagation = 0
    for a,b,c,p,q in product((F(1,4),F(1),F(3)),repeat=5):
        for i in range(-5,6):
            check(c*(b*(a*i-p)-q)==(a*b*c)*i-(c*b*p+c*q), "48. suffix costs")
            propagation += 1
    cubes = 0
    for T in (10**100,10**100+1,10**102):
        B = F(T,2)-100
        # exp(1/10) <= 1/(1-1/10) by the geometric series.
        high = F(T,2)+F(1,10)+5*F(10,9)
        check(high<=B+110 and 110/B<1, "48. unit bound")
        for M,n in product((F(T,2),F(T,2)+F(7,2),high), range(1,21)):
            alt = sum((-1)**(n-1-i)*comb(n-1,i)*(M/B)**i for i in range(n))
            check(alt==(M/B-1)**(n-1) and 0<=alt<=(110/B)**(n-1),
                  "48. alternating cube rank and decay")
            cubes += 1
    print("47-48. dyadic comparisons, negative, exact, changed, prefixes, suffixes, cube ranks:",
          tests, neg, equal, changed, prefixes, propagation, cubes)


# Sections 49–50. Closing depths, finite geometric contraction, reflected time and units.
def closing_lanes_760():
    from math import ceil
    # For the finite computations use exp(9.9)>exp(9)>2.5^9.
    lower = F(5,2)**9
    steps = sums = shifts = 0
    for p in range(1,9):
        s = 2*p
        D = lambda i: 3*(i+s)**p
        check(F(2+s,1+s)**p<=2, "49. translated majorant")
        for n in range(1,41):
            P = (n+1)**p
            check(D(n)>P/(lower-1000) and D(n)<=D(n+1)<=2*D(n), "49. closing threshold")
            for m,h in product(range(n,n+3), (1,D(n)-1,D(n),D(n)+1,2*D(n))):
                a = max(D(n),h)
                check(D(m)<=4*D(n) and lower*a-P>=1000*a>=max(D(m),h+1),
                      "49. output tail")
                steps += 1
    # On the two copies d=1-x, x maps a basis unit at depth i to
    # (i+2) times the one at 1000*i. Truncate at h.
    for h in (2,3,19,1000,1001,2005,10**6+1,10**10+3):
        def shift(v):
            return {1000*i:(i+2)*a for i,a in v.items() if 1000*i<h}
        def sub(a,b):
            t = a.copy()
            for i,s in b.items():
                t[i] = t.get(i,0)-s
            return {i:s for i,s in t.items() if s}
        def inverse(v):
            w = {}
            while v:
                w = sub(w,{i:-s for i,s in v.items()})
                v = shift(v)
            return w
        for i in range(1,min(h,120)):
            z = {i:1}
            y = inverse(z)
            check(sub(y,shift(y))==inverse(sub(z,shift(z)))==z, "49. contraction")
            sums += 1
    for j in range(24):
        for m in range(j+1,j+39):
            check(10*4**m>=4*(10*4**j) and F(99,10)*m-F(1,10)>9, "49. evaluation")
            shifts += 1
    exact = off = costs = matching = 0
    for m,a in product(range(11),range(-1000,1001)):
        t = F(a,96)
        u = 2**m*t
        digit = (-u)//1
        if u.denominator==1:
            check(digit==-int(u), "50. reflected grid point")
            exact += 1
        else:
            check(digit==-1-u//1 and digit%2==1-(u//1)%2, "50. reflected bins")
            off += 1
        check(((-u+2)//1)%2==digit%2 and (-t>F(3,8))==(t<-F(3,8)), "50. period and sign")
    for r,P in product(range(1,101),range(30)):
        R = lambda k: 5+2*P+2*k
        check(P-F(R(r),2)==-r-F(5,2) and P-F(R(r-1),2)==-r-F(3,2)<-r,
              "50. difference at r")
        costs += 1
    for c,s in product(range(1,65), range(36)):
        t = ceil((1+F(s,1)/F(c,2))**2)
        check(t==ceil(F((c+2*s)**2,c*c)), "50. physical cutoff in the exponent")
        matching += 1
    T = 10**100
    check(F(T-32,2)-1>F(T,2)-100 and 5*T<T*T, "50. leaf mass")
    print("49-50. tail shifts, contractions, evaluations, grid, off-grid, costs, units:",
          steps, sums, shifts, exact, off, costs, matching)


# Section 51. Weighted square, translated bins and the two-slab margin.
def high_slabs_760():
    from math import floor
    squares = off = margins = tight = heights = 0
    # Rational multiplicative mesh ratio represents a uniform grid in u.
    for m in range(1,27):
        q = F(31,30)
        lengths = [(q**(i+1)-q**i)/2 for i in range(m)]
        left = right = near = F(0)
        for i,j in product(range(m),repeat=2):
            w = lengths[i]*lengths[j]
            if i>j+1:
                left += w
                off += 1
            elif j>i+1:
                right += w
                off += 1
            else:
                near += w
        total = ((q**m-1)/2)**2
        check(left==right and left+right+near==total and
              left<=total/2<=left+near, "51. inner and outer sums at the diagonal")
        check(sum(abs(i-j)<=1 for i,j in product(range(m),repeat=2))==3*m-2,
              "51. closed grid boxes meeting the diagonal")
        squares += 1
    # The two consecutive floor errors can approach, but cannot reach, two.
    for k,r,s in product(range(9),range(131),range(10)):
        low = F(r,10)
        high = low+F(s,10)
        ell = k+floor(low)
        check(ell-high>k-2, "51. reverse margin")
        tight += int(ell-high<k-1)
        for x in (F(k),k+F(31,32)):
            for step in (low,(low+high)/2,high):
                out = floor(x+step)
                check(out>=ell and out-high>k-2 and out>=k, "51. forward and reverse")
                if low>=9:
                    check(out>=k+9 and out>=2*(k//2+1),
                          "51. one-tier gain")
                margins += 1
    check(tight>0, "51. need for two neighbors")
    # e>5/2 bounds the two contributions relative to exp(t+20+k).
    for j in range(40):
        for k in (2*j-2,2*j-1,2*j,2*j+7):
            check(F(2,5)**(16+k)+10*4**j*F(2,5)**(120+20+k)<1 and
                  20+k>=16 and 20+k-4>0, "51. thin output and floors")
            heights += 1
    print("51. grids, disjoint closures, slab bounds, one-neighbor failures, thinness:",
          squares, off, margins, tight, heights)


# Section 52. Extension, endpoint-homotopy and fiber signs over small free complexes.
def residue_maps_760():
    def add(*args):
        return tuple(tuple(map(sum,zip(*rows))) for rows in zip(*args))
    def scale(a,m):
        return tuple(tuple(a*b for b in r) for r in m)
    def sub(a,b):
        return add(a,scale(-1,b))
    def mul(a,b):
        check(len(a[0])==len(b),"matrix shape")
        return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
    def block(a,b,c,e):
        return tuple(r+s for r,s in zip(a+c,b+e))
    def diag(a,b):
        return ((a,0),(0,b))

    low=((0,0,0),(0,0,0),(0,1,0))
    h=((0,0,0),(0,0,1),(0,0,0))
    jv=((1,0,0),(0,0,0),(0,0,0))
    hi=((0,0),(1,0))
    ecount=chains=fibers=wrong=0
    for a,b,u in product(range(-3,4),repeat=3):
        c=((0,a,0),(b,u,-a))
        check(mul(hi,c)==scale(-1,mul(c,low)),"crossing degree")
        ch=mul(c,h)
        check(sub(mul(c,jv),mul(hi,ch))==sub(c,mul(ch,low)),"negative correction")
        ecount+=1

    ident=diag(1,1)
    zero=diag(0,0)
    g0=((0,1),(0,0))
    for q,t in product(range(-3,4),range(-1,3)):
        d=((0,0),(q,0))
        f=diag(t,t)
        for p0,p1,m in product(range(-2,3),range(-2,3),range(1,8)):
            p=diag(p0,p1)
            xm=scale((1-q)**m,ident)
            g=scale(sum((1-q)**i for i in range(m)),g0)
            check(add(mul(d,g),mul(g,d))==sub(ident,xm),"telescoping homotopy")
            pg=mul(p,g)
            fp=add(mul(f,xm),mul(d,pg),mul(pg,d))
            hh=mul(sub(p,f),g)
            check(mul(d,fp)==mul(fp,d),"chain replacement")
            check(sub(fp,f)==add(mul(d,hh),mul(hh,d)),"homotopy to f")
            check(sub(fp,p)==add(mul(sub(f,p),xm),mul(sub(mul(d,p),mul(p,d)),g)),"high reading error")
            chains+=1

        for a,b in product(range(-2,3),repeat=2):
            # P=I, Q=aI, psi=tI, H=b*g0, psi'=Q psi + dH + H d.
            Q=scale(a,ident)
            H=scale(b,g0)
            psi1=scale(a*t+b*q,ident)
            before=block(d,zero,f,scale(-1,d))
            after=block(d,zero,psi1,scale(-1,d))
            comp=block(ident,zero,H,Q)
            check(mul(comp,before)==mul(after,comp),"positive fiber correction")
            flipped=block(ident,zero,scale(-1,H),Q)
            wrong+=mul(flipped,before)!=mul(after,flipped)
            fibers+=1
    check(wrong>0,"sign is detectable")
    print("52 extension corrections, endpoint replacements, fiber maps, rejected opposite signs",ecount,chains,fibers,wrong)


# Sections 53–54. Fiber signs, representatives, depth doubling, graphs and parity.
def compact_columns_760():
    # Fiber projection at k has sign (-1)^(k-1). Modulo (i,j,F)X only -dl remains.
    signs=columns=projections=graphs=paths=folds=dropped=0
    for k,dl,fx in product(range(1,26),range(-3,4),range(-3,4)):
        image=(-1)**k*((fx-dl)-fx)
        check(image==(-1)**(k-1)*dl,"fiber projection sign")
        signs+=1
    for a,b,v,d in product(range(-3,4),range(-3,4),range(-3,4),range(1,9)):
        u=F(v,d)
        v1=b*u
        # q z' is a core arrow and u can have a denominator.
        check(-a*v1+(a*b)*u==0,"projected marked column")
        change=F(a-b,d+1)
        check(-a*change+a*((u+change)-u)==0,"independence of chosen lift")
        columns+=1
    # The added slab z has i(x,z)=(x+c*z,z,h*x+r*z), F(x,z)=(p*x+q*z,z).
    # At the earlier stage h'(w)=w[0] and s acts on the last two coordinates.
    for c,h,r,p,q in product(range(-1,2),repeat=5):
        def coordinates(w,y,choice):
            z=y[1]
            u=w[0]-choice-c*z
            return (w[1]-z,w[2]-h*choice-r*z-h*u,y[0]-p*choice-q*z-p*u)
        base=(2,-4,3)
        residue=(-1,2)
        start=coordinates(base,residue,0)
        for x,z,choice in product(range(-1,2),range(-1,2),range(-2,3)):
            w=(base[0]+x+c*z,base[1]+z,base[2]+h*x+r*z)
            y=(residue[0]+p*x+q*z,residue[1]+z)
            check(coordinates(w,y,choice)==start,"quotient independence")
            projections+=1
    for size in range(1,44):
        def delta(data):
            out=[0]*size
            for k,v in enumerate(data,1):
                for j in range(2*k,min(2*k+3,size+1)):
                    out[j-1]+=v*((j-k)%4-2)
            return out
        def op(vec):
            return [x-y for x,y in zip(vec,delta(vec))]
        def inverse(vec):
            row=vec[:]
            part=vec[:]
            for m in range(1,size.bit_length()+1):
                part=delta(part)
                check(not any(part[:(1<<m)-1]),"depth advancement")
                row=[x+y for x,y in zip(row,part)]
            check(not any(part),"finite sum ends")
            return row
        for i in range(size):
            col=[int(j==i) for j in range(size)]
            check(inverse(op(col))==op(inverse(col))==col,"two-sided deep inverse")
            paths+=1
    # For one input per lane, v lands in the core, head and echo blocks.
    # The two graph generators are g_a and d g_(a-1) in the current degree.
    for u,prev,L,A,v0,v1,v2 in product(range(-1,2),range(-1,2),range(-2,3),(-1,1),range(-2,3),range(-2,3),range(-2,3)):
        def reduction(vec):
            c,w,z,s,t=vec
            b=(z-v2*t)*A
            bp=w-v1*t-L*b
            return (c-v0*t,s-u*bp,t-prev*b),b,bp
        g=(0,1,0,u,0)
        dg=(v0*prev,L+v1*prev,A+v2*prev,0,prev)
        check(reduction(g)==((0,0,0),0,1) and reduction(dg)==((0,0,0),1,0),"graph kernel")
        col=(2,-3,4,-5,6)
        (e,s,t),b,bp=reduction(col)
        rep=(e+v0*t,v1*t,v2*t,s,t)
        check(tuple(x-b*y-bp*z for x,y,z in zip(col,dg,g))==rep,"graph representatives")
        check(reduction(rep)==((e,s,t),0,0),"section of graph quotient")
        dropped+=rep!=(e+v0*t,0,0,s,t)
        graphs+=1
    check(dropped>0,"graph representative needs the complete v term")
    # Dimensions from split cochain complexes: outgoing ranks r_i and cohomology h_i.
    for n in range(1,8):
        for bits in product((0,1),repeat=2*n-1):
            r=list(bits[:n-1])+[0]
            co=bits[n-1:]
            terms=[r[i-1]+co[i]+r[i] for i in range(n)]
            for parity in (0,1):
                dim=sum(terms[parity::2])-sum(r[parity::2])-sum(r[1-parity::2])
                check(dim==sum(co[parity::2]),"parity fold")
                folds+=1
    print("53-54 fiber signs, marked columns, stage quotients, deep columns, graphs, folded parity ranks, failures on dropping deep v components",signs,columns,projections,paths,graphs,folds,dropped)


# Section 55. Weighted lengths, monomial submodules and two cyclotomic cuts.
def measurable_relations_760():
    refinements=metric=monomials=identities=roundings=0
    for m,N,L,r,s in product(range(1,5),range(1,9),range(1,9),range(1,6),range(1,6)):
        a,b=F(m+1,7),F(2*m+1,9)
        w=a/N*b/L
        wp=a/(r*N)*b/(s*L)
        size=m*N*L
        check(size*w==size*r*s*wp==m*a*b,"normalized composition length")
        dims={(i*r+i0,j*s+j0) for i,j,i0,j0 in product(range(N),range(L),range(r),range(s))}
        check(len(dims)==N*L*r*s and all(i<N*r and j<L*s for i,j in dims),"power basis with refinement")
        refinements+=1
    # Monomial submodules of a truncated polynomial ring in two variables.
    for n in range(1,6):
        boxes=[frozenset((i,j) for i in range(a,n) for j in range(b,n)) for a,b in product(range(n+1),repeat=2)]
        for u,v in product(boxes,repeat=2):
            d=len(u|v)-len(u&v)
            check((d==0)==(u==v) and (len(u|v)==len(v))==(u<=v),"distance and inclusion")
            for t in boxes:
                check(len((u&t)^(v&t))<=d and len((u|t)^(v|t))<=d,"intersection and sum")
                mu=frozenset((i+1,j) for i,j in u if i+1<n)
                mv=frozenset((i+1,j) for i,j in v if i+1<n)
                check(len(((mu|t)-t)^((mv|t)-t))<=d,"image on quotient")
                metric+=1

    for p in (2,3,5,7,11,13):
        for n in range(1,6):
            N=p**n
            if N>27:
                continue
            step=N//p
            phi=(p-1)*step
            # In Z[X,Y] expand the product by exact coefficient arithmetic.
            u={(0,0):1}
            for a in range(1,N):
                if a%p==0:
                    continue
                out={}
                for (i,j),c in u.items():
                    out[i,j+1]=out.get((i,j+1),0)+c
                    out[i+a,j]=out.get((i+a,j),0)-c
                u=out
            lhs=u.copy()
            for k in range(p):
                lhs[0,k*step]=lhs.get((0,k*step),0)-1
            rem=lhs.copy()
            h={}
            for i in range(max(i for i,_ in rem),phi-1,-1):
                for j in range(phi+1):
                    c=rem.get((i,j),0)
                    if not c:
                        continue
                    h[i-phi,j]=c
                    for k in range(p):
                        idx=(i-phi+k*step,j)
                        rem[idx]=rem.get(idx,0)-c
            check(not any(rem.values()) and sum(h.values())==-1,"integral quotient and H(1,1)")
            check(sum(u.values())==0 and len(h)>0,"specialization")
            monomials+=len(h)
            identities+=1
    for p,n in product((2,3,5,7,11),range(2,12)):
        total=(p-1)*p**(n-1)
        classes=(p-1)*p**(n//2-1)
        for b in range(1,21):
            for a in range(b+1):
                kept=classes*((total//classes)*a//b)
                check(0<=F(a,b)-F(kept,total)<F(classes,total),"rounding per unit class")
                roundings+=1
    print("55 weighted refinements, distances, identities, quotient monomials, rounding bounds",refinements,metric,identities,monomials,roundings)


# Section 56. Finite towers, an affine wall grid, and reconstruction meshes.
def chamber_grids_760():
    from itertools import combinations
    towers=grids=points=contacts=windows=costs=0
    for n in range(2,8):
        for coeffs in product((-1,0,1),repeat=n-1):
            y=[(k+1)*(-1)**k for k in range(n)]
            def solve(stop,final):
                x=[0]*stop+[final]
                for j in range(stop-1,-1,-1):
                    x[j]=y[j]+coeffs[j]*x[j+1]
                return x
            v=solve(n-1,y[-1])
            actual=[v[i]-coeffs[i]*v[i+1] for i in range(n-1)]+[v[-1]]
            check(actual==y,"back substitution")
            for first,stop in combinations(range(n),2):
                folded=sum(y[i]*prod(coeffs[first:i]) for i in range(first,stop))
                check(v[first]==folded+prod(coeffs[first:stop])*v[stop],"skipped levels")
                towers+=1
    # Unit square, side length 1/N, integer coordinates scaled by N.
    for N in (1,2,3,5,8,13,16,32):
        for a,b,c in ((1,-1,0),(1,0,N//2),(0,1,N),(2,-1,N//3),(1,1,N),(3,2,2*N+1)):
            met=0
            for i,j in product(range(N),repeat=2):
                vals=[a*(i+u)+b*(j+v)-c for u,v in product((0,1),repeat=2)]
                if min(vals)<=0<=max(vals):
                    met+=1
                    # For every sampled point in C, the box of side at most one
                    # through the point lies in the closed threefold dilation.
                    for x,y in product(range(5),repeat=2):
                        for h,k in ((-4,-4),(-4,4),(4,-4),(4,4)):
                            check(abs((4*i+x+h)-(4*i+2))<=6 and abs((4*j+y+k)-(4*j+2))<=6,"3C containment")
                        points+=1
            check(met<=4*N,"affine wall count")
            contacts+=met
            grids+=1
    for m in range(1,21):
        length=F(1)
        depth=0
        while length>F(1,2**m):
            left=length/2+length/8
            right=length/2-length/8
            check(left==length-right==length*F(5,8) and right<length/2-length/16,"smooth overlap")
            length=left
            depth+=1
            windows+=1
        check(depth<=2*m,"logarithmic reconstruction")
        sum_cost=F(0)
        for j in range(1,2049):
            extra=(j*j-1).bit_length()
            check((1<<extra)>=j*j and (extra==0 or (1<<(extra-1))<j*j),"mesh ceiling")
            mj=m+extra
            check(F(1,1<<mj)<=F(1,(1<<m)*j*j),"summable meshes")
            sum_cost+=F(1+mj,1<<mj)
            costs+=1
        check(sum_cost<=F(8*(1+m),1<<m),"sampled mesh cost")
    print("56 skipped intervals, grids, wall cells, box tests, bisections, Laurent meshes",towers,grids,contacts,points,windows,costs)


# Section 57. Bands, explicit monomials, gain in precision, and truncation of period columns.
def local_transport_760():
    exact=widths=products=survivors=weights=windows=edges=0
    for p,m,j in product((2,3,5),range(1,4),range(1,4)):
        im={t*p**m for t in range(p**j)}
        ker={t for t in range(p**(m+j)) if t%p**m==0}
        check(im==ker and len(im)==p**j,"flat band model")
        exact+=1
    for b,f,w,e,m in product(range(1,6),range(1,5),range(1,6),range(1,6),range(1,5)):
        # Length divided by log p. Adding a spectator at reference width b cancels.
        rank=F(m*w*e*f,b**3)
        check(rank==F(m*w*e*f*b,b**4),"full-width spectator")
        check(rank==F((m+1)*w*e*f,b**3)-F(w*e*f,b**3),"length additive in precision")
        widths+=1
    for bs in product((1,2,3),repeat=3):
        for units in product((-1,1),repeat=3):
            # Homogeneous product of (V^b-u X^b); track exponent of V.
            coeff={0:1}
            for b,u in zip(bs,units):
                nxt={}
                for i,v in coeff.items():
                    nxt[i+b]=nxt.get(i+b,0)+v
                    nxt[i]=nxt.get(i,0)-u*v
                coeff=nxt
            w=sum(bs)
            check(coeff[w]==1,"monic product")
            for H in range(w+1,w+5):
                for a in range(H+1,H+9):
                    rem={a:1}
                    for power in range(a,w-1,-1):
                        val=rem.pop(power,0)
                        for i,v in coeff.items():
                            if i==w:
                                continue
                            pos=power-w+i
                            rem[pos]=rem.get(pos,0)-val*v
                    check(all(a-i>a-H for i,v in rem.items() if v),"explicit X divisibility")
                    products+=1
    for n in range(1,12):
        for bits in product((0,1),repeat=n):
            j=sum(bits)
            check(sum(b==0 for b in bits)==n-j,"surviving depth increments")
            survivors+=1
    for n,j,q,C in product(range(1,23),range(25),(1,2,4,9),(F(0),F(1,2),F(4,3),F(11,7))):
        t=q*(max(n-j,0)-C)
        k=-(-t.numerator//t.denominator)
        check(k-1<t<=k,"lattice rounding")
        kd=F(k,q)
        for r in (F(1,9),F(2,3),F(1),F(7,5),F(4)):
            check(j+r*kd>=n*min(r,1)-r*C,"difference estimate at minimum order")
            weights+=1
    for step,h,loss,k in product((1,2,3,4,8,9),range(8),range(8),range(19)):
        # delta=1/step. The worst possible omitted monomial has order N*step-h-loss.
        N=(k+h+loss+step-1)//step
        check(N*step-h-loss>=k and N*step>=k,"transported and target tails")
        if N:
            check((N-1)*step-h-loss<k,"one shorter truncation loses the estimate")
            edges+=1
        windows+=1
    print("57 bands, widths, monomial reductions, precision paths, gain bounds, truncations, sharp cutoffs",exact,widths,products,survivors,weights,windows,edges)


# Section 58. Finite models for guard division, fiber signs, depth growth and bands.
def compact_depths_760():
    guards=distinct=fibers=steps=lengths=series=towers=0
    # R=F_2[t]/t^m; P=t^k, x=t^h, J=t^(k+h), x'=x+t^(m-k).
    # Multiplication by P is noninjective and the two lifts may differ.
    for m in range(3,10):
        mask=(1<<m)-1
        for k in range(1,m-1):
            for h in range(1,m-k):
                for f in range(1<<m):
                    x=f<<h & mask
                    y=x ^ (f<<(m-k) & mask)
                    check((x<<k & mask)==(y<<k & mask)==(f<<(k+h) & mask),"Px=xP=J")
                    check((x<<(k+h) & mask)==(y<<(k+h) & mask),"J kills the discrepancy")
                    distinct+=int(x!=y)
                    guards+=1
    check(0<distinct<guards,"nonunique divisions before correction")
    # A complex with d^0(a,b)=a and d^1=0. j is scalar, y and z are closed.
    for r in (2,3,4,5):
        for j,a,b,y,u,v,z in product(range(r),repeat=7):
            def cycle(A,B,Y):
                return A%r,j*A%r,(j*B-Y)%r
            c=cycle(a,b,y)
            check((j*c[0]-c[1])%r==0,"differential on shifted local term")
            check(cycle(a+u,b+v,y)==tuple((x+w)%r for x,w in zip(c,(u,j*u,j*v))),"change of global lift")
            check(cycle(a,b,y+z)==(c[0],c[1],(c[2]-z)%r),"change of closed local lift")
            fibers+=1
    # On a torsion group Z/p^e, the transition on the right of the reduction sequence
    # is multiplication by p on H^{j+1}[p^{a+1}]. Composing e such maps gives zero.
    for p,e,a in product((2,3,5),range(1,6),range(1,8)):
        q=p**e
        for x in range(0,q,p**max(0,e-a-1)):
            check((p*x)*p**a%q==0 and (p**e*x)%q==0,"bounded torsion tower")
            towers+=1
    for n in range(1,9):
        for ms in product((4,5,7),repeat=n-1):
            s=sum((-3)**mask.bit_count()*prod(x for i,x in enumerate(ms) if not mask>>i&1) for mask in range(1<<(n-1)))
            check(s==prod(x-3 for x in ms),"commuting leaf projectors")
            lengths+=1
    # e^9.9 > 1+9.9 > 5. Test the weaker integral factor 5.
    for n,d,s,u in product(range(1,41),range(3),range(8),(0,1,4,8)):
        P=n*n+u
        D=(n+4)**2+u
        Dm=(n+d+4)**2+u
        check(D>=1+P and Dm<=2**d*D and 5*(D+s)-P>=4*D+2*s+1>=Dm+2*s+1,"improvement on lanes")
        steps+=1
    for p,f,m in product((2,3,5,7),range(1,11),range(1,31)):
        N=(m+f-1)//f
        co=[0]*(m+f)
        for i in range(N):
            a=p**(N-1-i)
            co[f*i]+=p*a
            co[f*(i+1)]-=a
        check(co[:m]==[p**N]+[0]*(m-1) and co[f*N]==-1,"reverse arrow on truncated band")
        series+=1
    print("58 guard divisions, unequal lifts, fiber signs, torsion transitions, band lengths, gains, reverse arrows",guards,distinct,fibers,towers,lengths,steps,series)


# Section 59. Frobenius rescaling, exact power-series division, bounds and finite tail contractions.
def series_windows_760():
    rescalings=truncations=rows=depths=tails=contractions=0
    # Exponents rescale by p^h including for h negative. Round input up.
    for p,h,k in product((2,3,5,7),range(-4,5),range(1,101)):
        ratio=F(p)**h
        n=-(-k//ratio)
        check(ratio*(n-1)<k<=ratio*n,"rescaled Frobenius order")
        rescalings+=1
    def convolution(a,b):
        z=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                z[i+j]+=u*v
        return z
    # Constant coefficient has valuation w. Divide to finite order, with signs.
    for p,w,f in product((2,3,5,7),range(1,5),range(1,8)):
        q=[1]
        for j in range(w):
            q=convolution(q,[-p]+[0]*(f+j-1)+[1])
        check(q[0]==(-p)**w and q[-1]==1 and all(t%p==0 for t in q[:-1]),"distinguished product")
        for b in ([1]+[0]*27,[(-1)**j*(j+2) for j in range(28)]):
            A=[]
            for j,c in enumerate(b):
                A.append(F(c-sum(q[i]*A[j-i] for i in range(1,min(j,len(q)-1)+1)),q[0]))
                check(p**((j+1)*w)%A[-1].denominator==0,"forward denominator bound")
                rows+=1
            check(convolution(q,A)[:len(b)]==b,"forward division on window")
            truncations+=1
    for i,l in product(range(40),(F(2,3),F(1),F(17,5),F(5))):
        Din=F(i,7)
        lower=(2000*Din+3*l)/F(102,100)
        check(lower>=1000*Din+l,"positive threshold gain")
        depths+=1
    for P,n,s,r in product(range(-5,6),range(3),range(7),range(1,16)):
        S=abs(P)+1+s
        Din=F(S)+F(r,11)
        check(1000*Din-P>2**n*S+1,"omitted tails stay omitted")
        tails+=1
    # Two-term pairing perturbed by a strict upper-depth shift T.
    for size in range(1,32):
        for h in (1,2,3,5):
            def T(x):
                return [0]*min(h,size)+x[:max(size-h,0)]
            def invert(x):
                y=[0]*size
                for _ in range((size+h-1)//h):
                    y=[a-b for a,b in zip(x,T(y))]
                return y
            def diff(x):
                return [a+b for a,b in zip(x,T(x))]
            for j in range(size):
                z=[int(i==j) for i in range(size)]
                check(invert(diff(z))==z==diff(invert(z)),"geometric contraction on basis vectors")
                contractions+=1
    print("59 rescalings, truncations, series rows, positive depth bounds, omitted tails, paired contractions",rescalings,truncations,rows,depths,tails,contractions)


# Section 60. Cyclic modules, cone images, logarithmic Haar generators and bound on changes.
def integral_residue_760():
    cones=maps=seqs=indices=shifts=0
    # Discrete lengths divided by log p. The coefficient complexes in the
    # cone test are split, with cohomology finite cyclic in adjacent degrees.
    for p in (2,3,5):
        for i,j in product(range(5),repeat=2):
            for a in range(1,6):
                b=j+1
                right={p**b*u%(p**j) for u in range(p**j) if u*p**(a+b)%(p**j)==0}
                left={u%(p**min(a,i)) for u in range(p**min(a+b,i))}
                check(right=={0} and len(left)==p**min(a,i),"image at the earlier precision equals the quotient")
                cones+=1
            for k in range(max(j-i,0),j+2):
                table=[(p**k*x)%(p**j) for x in range(p**i)]
                kernel=table.count(0)
                coker=p**j//len(set(table))
                check(coker*p**i==kernel*p**j,"isogeny sign for a torsion map")
                maps+=1
                # Direct sum with multiplication by p^h on the free part.
                for h in range(5):
                    mod=p**(h+1)
                    lattice_index=mod//len({p**h*x%mod for x in range(p)})
                    actual=F(coker*lattice_index,kernel)
                    predicted=F(p)**(h-i+j)
                    check(actual==predicted,"coker minus kernel includes free lattice change")
                    indices+=1
        # 0 -> Z_p + Z/p^a -> Z_p + Z/p^b -> Z/p^d + Z/p^(b-a) -> 0
        # via (p^d,p^(b-a)). The mismatch in the saturated image has length d.
        for b,d in product(range(7),range(6)):
            for a in range(b+1):
                sat=(p**b)//(p**a)
                sizeZ=p**d*sat
                lengthZ=d+b-a
                check(sizeZ==p**lengthZ and sizeZ//sat==p**d,"torsion discrepancy quotient")
                check(a+lengthZ-b==d and -a+d-lengthZ==-b,"generator under exact sequence")
                seqs+=1
    for a in range(5):
        for n in range(1,6):
            for exponents in product(range(-a,a+1),repeat=n):
                # Diagonal lattices between p^a L and p^-a L.
                check(abs(sum(exponents))<=a*n,"residue displacement")
                shifts+=1
    print("60 cone images, torsion maps, isogenies, exact sequences, diagonal bounds",cones,maps,indices,seqs,shifts)


# Section 61. Example at p=3, half-open phase tests, annihilators and monic remainders.
def frequency_annihilator_760():
    def frequencies(p,u):
        f=1
        a=[]
        while f<p*u:
            a.append(f)
            f*=p
        return a
    def selected(fs,h,s,u):
        return [f for f in fs if s*h<=f<u*h]
    base=frequencies(3,4)
    check(base==[1,3,9],"A_4 maximal frequency")
    for h,expected in [(1,[1,3]),(2,[3]),(F(9,4),[3]),(F(5,2),[3,9])]:
        check(selected(base,h,1,4)==expected,"p=3 phase in [1,4)")
    # The left endpoint at h=1 is included; for all h>1 it fails 1>=h.
    phases=polys=coeffs=remainders=nonzero=equalities=0
    for p,u in product((2,3,5,7),(F(5,4),2,3,4,5,7,F(15,2),10)):
        fs=frequencies(p,u)
        top=fs[-1]
        check(top<p*u<=p*top,"strict maximum")
        for h in (F(t,17) for t in range(17,17*p)):
            for s in (1,F(1+u,2)):
                large=fs+[p*top,p*p*top]
                got=selected(fs,h,s,u)
                check(got==[f for f in large if s<=f/h<u],"all jets included, right endpoint excluded")
                phases+=1
        for w in range(1,4):
            q=[1]
            for f in fs*w:
                z=[0]*(len(q)+f)
                for i,c in enumerate(q):
                    z[i]-=p*c
                    z[i+f]+=c
                q=z
            d=len(q)-1
            check(q[-1]==1 and d==w*sum(fs) and q[0]==(-p)**(w*len(fs)),"monic product")
            polys+=1
            for i,c in enumerate(q):
                check(c%p**((d-i+top-1)//top)==0,"valuation of a coefficient")
                coeffs+=1
            # Long division, independently comparing the next remainder with
            # multiplication of the previous remainder by X followed by one step.
            prev=None
            for j in (0,*range(d,d+44)):
                raw=[0]*j+[1]
                for t in range(j,d-1,-1):
                    c=raw[t]
                    if c:
                        for k,v in enumerate(q):
                            raw[t-d+k]-=v*c
                check(not any(raw[d:]),"monic remainder degree")
                c=(raw+[0]*d)[:d]
                if prev is not None:
                    a=[0]+prev
                    check(c==[a[k]-q[k]*a[-1] for k in range(d)],"step recurrence")
                if j>=d:
                    prev=c
                for k,b in enumerate(c):
                    if b:
                        gap=j-k
                        check(gap>=0 and b%p**((gap+top-1)//top)==0,"monic remainder valuation")
                        nonzero+=1
                        if gap>0 and gap%top==0 and b%p**(1+gap//top):
                            equalities+=1
                remainders+=1
    check(equalities>0,"sharp examples among the nonconstant reductions")
    print("61 example frequencies at 2 and 5/2, phase ranges, products, coefficients, remainders, nonzero terms, equalities",
          selected(base,2,1,4),selected(base,F(5,2),1,4),phases,polys,coeffs,remainders,nonzero,equalities)


# Section 62. Finite diagonal charts, two-term complexes, and signs of the folded comparison.
def chart_distance_760():
    distances=slopes=folds=signs=0
    for r in range(1,4):
        for L in product(range(-2,3),repeat=r):
            for M in product(range(-2,3),repeat=r):
                meet=[max(a,b) for a,b in zip(L,M)]
                join=[min(a,b) for a,b in zip(L,M)]
                d=(sum(meet)-sum(L))+(sum(meet)-sum(M))
                P=max(max(map(abs,L)),max(map(abs,M)))
                check(abs(sum(L)-sum(M))<=d==sum(meet)-sum(join)<=2*P*r,"finite lattice distance")
                distances+=1
    for p,b in product((2,3,5),range(1,6)):
        N=p**b
        for h in range(8):
            values=[(p**h*x)%N for x in range(N)]
            ker=values.count(0)
            coker=N//len(set(values))
            check(ker==coker==p**min(h,b),"kernel and cokernel orders")
            for m,n in product(range(4),repeat=2):
                # One nonzero elementary divisor, plus m,n free summands.
                check(N**m<=ker*N**m<=p**(b*m+h) and N**n<=coker*N**n<=p**(b*n+h),"uniform slope errors")
                slopes+=1
    for i,t in product(range(1,13),range(-9,10)):
        check((-1)**i*(-t)==(-1)**(i-1)*t,"chain sign for negative differential on local component")
        signs+=1
    for n in range(1,7):
        for charge in product(range(-2,3),repeat=n):
            # Entries are the logarithmic differences e(M^i)-e(L^i), horizontal degree i.
            evenH=sum(-x for i,x in enumerate(charge) if (i+1)%2==0)
            oddH=sum(-x for i,x in enumerate(charge) if (i+1)%2!=0)
            shift=sum((-1)**i*x for i,x in enumerate(charge))
            check(evenH-oddH==shift and abs(shift)<=sum(map(abs,charge)),"degree shift and reversed order")
            J=7
            K=-5
            residue=J+shift
            check(K+evenH-oddH+J-residue==K,"generator translation")
            folds+=1
    print("62 chart distances, two-term slopes, differential signs, folded charges",distances,slopes,signs,folds)


# Section 63. Finite disk, lift and specialization calculations only.
def disk_parameters_760():
    from math import floor
    gains=inverses=weights=shifts=phases=annulus=charges=0
    for r,eta,Q in product((F(2,3),F(7,5),F(13,10)),(F(3,5),F(7,8)),(4,7,9)):
        check(r*eta*Q>1,"positive slope")
        for D,j in product((F(i,5) for i in range(31)),range(50)):
            v=floor(r*(D+j*eta*Q))-floor(r*D)-j-1
            check(v>=j*(r*eta*Q-1)-2,"denominator of weighted inverse series")
            gains+=1
    for p,a,Q,w in product((2,3,5),range(1,6),range(1,8),range(1,4)):
        M=p**a
        for i in range(14):
            u=[int(k==i) for k in range(14)]
            v=u
            for _ in range(w):
                v=[(x-p*y)%M for x,y in zip([0]*Q+v,v+[0]*Q)]
            for _ in range(w):
                v=[sum(p**j*v[k+(j+1)*Q] for j in range(a) if k+(j+1)*Q<len(v))%M for k in range(len(v)-Q)]
            check(v==u,"iterated left inverse on basis vectors with output padding")
            inverses+=1
    r=F(4,5)
    eps=F(1,8)
    for n in range(41):
        H=32*(n+100)**2
        P=(n+1)**2
        for m in range(max(n-2,0),n+3):
            K=32*(m+100)**2
            check(K-H<=eps*H/(2*r) and eps*H/(2*r)>P,"weight assumptions")
            for i in range(1,10):
                D=(H+i)/r
                check(floor(r*D)-H>0 and eps*D-P+H-K>0,"weighted disk perturbation")
                weights+=1
            check(K<=F(6,5)**2*H and 4*H-P>=max(H+1,K) and eps*H>P,"tail stays above the threshold")
    for M in (5,7,9,11):
        for A in range(1,M):
            if gcd(A,M)!=1:
                continue
            for x,y,z in product(range(M),repeat=3):
                # Solve X_i=Y_i+A X_{i-1} on i=-1,0,1 with X_0=0.
                v=-y*pow(A,-1,M)%M
                u=(v-x)*pow(A,-1,M)%M
                check([(b-A*a)%M for a,b in ((u,v),(v,0),(0,z))]==[x,y,z],"two-sided section")
                shifts+=1
    l=100
    for i,j,delay in product(range(l),range(l),(10,11,41,149)):
        d=delay+i-j
        if d%l:
            continue
        a=d//l
        check(a>=0 and (a>0 or 10*i<=10*j-97),"nonnegative winding and triangular constant term")
        phases+=1
    for M in (3,9,5,7,8):
        for s in range(1,M):
            if gcd(s,M)!=1:
                continue
            images=set()
            for h in product(range(M),repeat=3):
                v=tuple((x-s*y)%M for x,y in zip((0,)+h,h+(0,)))
                I=[i for i,x in enumerate(h) if x]
                J=[j for j,y in enumerate(v) if y]
                if I:
                    check(min(J)==min(I) and max(J)==max(I)+1,"Laurent endpoint exponents")
                check(sum(x*pow(s,k-1,M) for k,x in enumerate(v))%M==0,"evaluation at a unit")
                images.add(v)
                annulus+=1
            check(len(images)==M**3 and M**4//len(images)==M,"injectivity and quotient order")
    for p,a in product((3,5,7,11),range(9)):
        check(all(gcd(s,p)==1 for s in (1,2)) and [s-1 for s in (1,2)]==[0,1],"unit parameters")
        phi=1-p**a
        v=1-phi
        e=0
        while v%p==0:
            v//=p
            e+=1
        check(e==a and e-a==0,"integral cokernel and change of orientation in log p units")
        charges+=1
    print("63 disk gains, iterated inverse basis tests, weights, orbit sections, windings, Laurent products, signs",gains,inverses,weights,shifts,phases,annulus,charges)


# Section 64. Connecting classes, jets, ordinary generators and saturated local quotients.
def connecting_760():
    lifts=jets=products=orientation=sums=contrasts=0
    for x,y,u,v,n in product(range(-2,3),repeat=5):
        # Arrow to the puncture coordinate of (64.1); two-term complexes with
        # component differential n. The change of lift is a fiber boundary.
        d=lambda a,b:(n*a,n*b,a-b)
        z=tuple(B-A for A,B in zip(d(x,y),d(x+u,y+v)))
        check(z==d(u,v) and z[0]-z[1]==n*z[2],"connecting cycle and coboundary")
        check(d(0,y)[2]==-y,"negative restriction on a pure filling")
        lifts+=1
    for p,f,w in product((2,3,5,7),(1,2,3,4,5),range(1,6)):
        # Jet ring Q[X]/((X^f-p)^w) represented over Q[t]/t^w with X^f=p+t.
        def mul_x(poly):
            q={}
            for (i,j),a in poly.items():
                if i+1<f:
                    q[i+1,j]=q.get((i+1,j),0)+a
                else:
                    q[0,j]=q.get((0,j),0)+p*a
                    if j+1<w:q[0,j+1]=q.get((0,j+1),0)+a
            return {k:v for k,v in q.items() if v}
        for i,j in product(range(f),range(w)):
            r={(f-1,j+a):F((-1)**a,p**(a+1)) for a in range(w-j)}
            for _ in range(i):r=mul_x(r)
            check(mul_x(r)=={(i,j):1},"division by X on every jet basis element")
            jets+=1
    for a,n,m,k in product(range(1,8),range(5),range(5),range(-2,3)):
        p=3
        # Integral lattice inclusion (p^n,p^m); direct enumeration with ample precision.
        N=p**a
        factors=[N//len({p**b*i%N for i in range(N)}) for b in (n,m)]
        check(prod(factors)==p**(min(a,n)+min(a,m)),"finite lattice image")
        products+=1
        eZ,gR=k,m
        mark=-eZ-n
        answer=mark+(-gR)-(-eZ)+gR
        check(answer==-n,"translation (64.2) after cancellation, log p units")
        orientation+=1
    # Two cone contributions and the away-from-p correction, in units of log p.
    for mp,ep,h0,h1,h2,h3,h4 in product(range(4),repeat=7):
        away=h1+h2
        beta=mp+ep-away
        length_coker=h0+away
        high=h3-h4
        common=13
        k=common-high
        sel=common+length_coker
        check(k-sel==-length_coker-high,"integral change of condition")
        g=beta-mp+sel-k
        check(g==ep+h0+high,"all non-p terms cancel in (64.3)")
        contrasts+=int(g!=(mp+ep+away)-mp+sel-k)
        sums+=1
    check(contrasts==15360,"detect reversed away-from-p sign")
    print("64 fiber lifts, jet inverses, lattice images, translations, saturated sums, detected sign reversals",lifts,jets,products,orientation,sums,contrasts)


# Section 65. Deleted join signs, triangular inverses and finite-band calculations.
def delayed_matrices_760():
    from itertools import combinations
    faces=mixed=paths=triangles=bands=bounds=0
    for m in range(1,8):
        # Pairs (target, source) with target nonempty. Pure source values
        # are read from the pure target copy at the same underlying face.
        def delta(x,part=None):
            r={}
            for (T,B),c in x.items():
                for a in range(m):
                    bit=1<<a
                    mask=T|B
                    if bit&mask:continue
                    s=c*(-1)**((mask>>(a+1)).bit_count())
                    choices=[(T,B|bit),(T|bit,B)]
                    if B==0:choices.append((bit,T))
                    for i,k in enumerate(choices):
                        if part is not None and part!=i:continue
                        r[k]=r.get(k,0)+s
            return {k:v for k,v in r.items() if v}
        for T in range(1,1<<m):
            for B in range(1<<m):
                if T&B:continue
                x={(T,B):1}
                check(delta(delta(x))=={},"signed two additions")
                check(delta(delta(x,0),0)=={},"fixed target row squares to zero")
                if not B and T.bit_count()+1<m:
                    def missing(y):
                        return {k:v for k,v in delta(y).items() if k[1]!=T or k[0].bit_count()!=1}
                    # Omitting the first-target term changes the pure-source contribution.
                    check(len(delta(x))==3*(m-T.bit_count()) and len(missing(x))==2*(m-T.bit_count()),"third type of face map")
                    mixed+=1
                faces+=1
    for n in range(1,11):
        for k in range(5):
            T=[[((i*7+j*11+k)%5-2) if i>j else 0 for j in range(n)] for i in range(n)]
            A=[[T[i][j]+(i==j) for j in range(n)] for i in range(n)]
            D=[[int(i==j) for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(i):
                    for l in range(i-j):
                        for mid in combinations(range(j+1,i),l):
                            seq=(j,)+mid+(i,)
                            D[i][j]+=prod(-T[y][x] for x,y in zip(seq,seq[1:]))
                            paths+=1
            def ident(a,b):
                return all(sum(a[i][h]*b[h][j] for h in range(n))==int(i==j) for i,j in product(range(n),repeat=2))
            check(ident(A,D) and ident(D,A),"triangular path inverse on both sides")
            triangles+=1
    for m,f,i in product(range(1,7),range(1,7),range(-8,9)):
        # Compression of the shift by m to [i,i+f] and [i-f,i].
        def kernel_and_image(lo,hi):
            return {x for x in range(lo,hi+1) if x+m>hi},{x+m for x in range(lo,hi+1) if x+m<=hi}
        k,_=kernel_and_image(i,i+f)
        _,im=kernel_and_image(i-f,i)
        check((i not in k and i in im)==(f>=m),"threshold for common-entry test")
        bands+=1
    for a,b,c,u,v,w in product((F(1,2),F(5,4),F(3)),(3,4),(0,2,5),(F(1,3),F(4,3)),(2,3),(0,3)):
        for i in range(-30,31):
            j=min(a*i,b*i)-c
            out=min(u*j,v*j)-w
            check(out>=min(u*a*i,v*b*i)-(v*c+w),"propagation of the delay offset")
            bounds+=1
    print("65 deleted faces, pure mixed tests, paths, triangular matrices, band tests, delay bounds",faces,mixed,paths,triangles,bands,bounds)


# Section 66. Free presentations, fiber extension, split columns and volume factors.
def short_star_models_760():
    from itertools import combinations
    homs=extensions=contrasts=rows=marks=volume=0
    # For alpha: F_2^3 -> F_2^2 and f: F_2^3 -> F_2,
    # [f] = 0 iff f vanishes on ker(alpha).
    def dot(x,y):return (x&y).bit_count()%2
    for a,b in product(range(8),repeat=2):
        ker=[x for x in range(8) if dot(a,x)==dot(b,x)==0]
        through={a*i^b*j for i,j in product((0,1),repeat=2)}
        values=set()
        for f in range(8):
            v=tuple(dot(f,x) for x in ker)
            check((not any(v))==(f in through),"finite Freyd embedding")
            values.add(v)
            homs+=1
        check(len(values)*len(through)==8,"size of the evaluated quotient")
    # Matrices M -> J in a single three-degree window. Use rank-at-most-one
    # differentials M(x,y)=(x,0), J(x,y)=(k*x,0).
    for k,a,b,c,t in product(range(-2,3),repeat=5):
        # f^(n-1)(x,y) = (a*x,b*x+c*y), f^n(x,y)=(k*a*x+t*y,y).
        for x,y,z in ((1,0,0),(0,1,0),(0,0,1),(2,-3,4)):
            m=(x,0)
            j=(a*x,b*x+c*y-z)
            val=(k*a*m[0]+t*m[1]-k*j[0],m[1])
            check(val==(0,0),"extension row annihilates the previous fiber differential")
            contrasts+=int(k*a*m[0]+t*m[1]+k*j[0]!=0)
            extensions+=1
    check(contrasts>0,"test sign is visible")
    for d in range(2,10):
        for l in range(1,d+1):
            for S in combinations(range(d),l):
                check(len(S)-1+len(set(range(d))-set(S))==d-1,"last degree on a firm scheme")
                for r in range(5):
                    H=31
                    M=H+3
                    h=2000+r
                    cut=h-M*len(S)
                    check(cut-H>=h+1-M*(len(S)+1),"gain for a later target vertex")
                    check(cut+M*d+3>=h+1-M,"gain for a first target vertex")
                    rows+=1
    for e,w in product(range(-7,8),range(-8,9)):
        unit=(0,w)
        betti=(e*w,w)
        check(tuple(x-y for x,y in zip(unit,betti))==(-e*w,0),"split Betti column")
        check(tuple(x-y for x,y in zip(unit,unit))==(0,0),"every finite component cancels")
        marks+=1
    for d in range(1,5):
        for factors in product((F(1,2),F(3,4),F(1),F(5,3),F(9,2)),repeat=d):
            q=prod(x.denominator for x in factors)
            p=prod(x.numerator for x in factors)
            widths=prod(12*x for x in factors)
            check(q*widths==p*12**d,"distributed external sums")
            if len(set(factors))==1:
                check(F(p,q)==factors[0]**d,"equal-side cube factor")
            volume+=1
    print("66 Hom classes, fiber extensions, sign detections, mixed rows, split columns, volume factors",homs,extensions,contrasts,rows,marks,volume)


# Section 67. Finite bands, homotopies, the signed fiber quotient and last-face rank estimates.
def fiber_homotopy_760():
    retained=squares=signs=detected=contractions=lifts=estimates=0
    for first,f in product(range(-7,8),range(8)):
        source=range(first,first+f+1)
        target=range(first-f,first+1)
        for i in source:
            column=tuple(int(j==i) for j in target)
            check(sum(column)==int(i==first),"only common depth survives the change of band")
            retained+=1
    # Maps between scalar two-periodic complexes. d_n=0 or 1, with
    # d_{n-1}+d_n=1. Take h_n nonzero only where d_{n-1}=1.
    def d(n):
        return n%2
    for a,b,f,g in product(range(-2,3),repeat=4):
        def h(n):
            return (g*a-b*f)*d(n-1)
        for n in range(1,7):
            check(d(n-1)*h(n)+h(n+1)*d(n)==g*a-b*f,"given homotopy")
            for x,y in ((1,0),(0,1),(-3,2),(4,-2)):
                new=(a*x,b*y+h(n)*x)
                after=(d(n)*new[0],g*new[0]-d(n-1)*new[1])
                before=(a*d(n)*x,b*(f*x-d(n-1)*y)+h(n+1)*d(n)*x)
                check(after==before,"homotopy correction with plus sign")
                if x==0:
                    check(new==(0,b*y),"vanishing correction for local representative")
                detected+=int(after[1]!=b*(f*x-d(n-1)*y)-h(n+1)*d(n)*x)
                squares+=1
    check(detected>0,"the wrong homotopy sign must be detected")
    # Split embedding x |-> (x,0), projection to the *second* coordinate.
    for n in range(1,9):
        for x,z,y in product(range(-3,4),repeat=3):
            dx=d(n)*x
            dy1=x-d(n-1)*z
            dy2=-d(n-1)*y
            q=(-1)**(n-1)*y
            check((-1)**n*dy2==d(n-1)*q,"signed quotient map is a cochain map")
            signs+=1
            if y==0:
                dh=(d(n-1)*z,z)
                hd=(dy1,0)
                check((dh[0]+hd[0],dh[1]+hd[1])==(x,z),"kernel contraction")
                contractions+=1
            if n==1:
                # Put -(z,y) in the local term. Changing the chosen global lift
                # by x adds d(x,0); it cannot change the quotient class.
                adjusted=(d(0)*x,x-z,-y)
                check(adjusted[0]==0 and adjusted[2]==-q,"negative local lift, positive projection")
                lifts+=1
    for count in range(1,8):
        facets=list(range(1,count+1)) if count>1 else []
        for C,c in product((1,2,4),(1,3,5)):
            for A in range(1+C*sum(facets)//c,5+C*sum(facets)//c):
                full=c*A**(count-1)
                inc=sum(k*A**(count-2) for k in facets)
                eta=full-C*inc
                check(eta>0,"choice of height before the depth")
                for N in (6,11,99,2003):
                    start=3
                    residual=full*(N-start)-inc*(C*N+7)-23
                    check(residual==eta*N-(start*full+7*inc+23),"fixed losses at the last face")
                    estimates+=1
    print("67 band columns, homotopy squares, sign contrasts, quotient maps, contractions, negative lifts, rank bounds",
          retained,squares,detected,signs,contractions,lifts,estimates)


# Section 68. Noninvariant complements, stable preimages of graphs and rank products over F_3.
def mobile_cuts_760():
    contrasts=graphs=projections=products=0
    for prime in (2,3,5,7,11,13):
        for a in range(prime):
            complement={(k*a%prime,k) for k in range(prime)}
            check((1,0) not in complement,"the image of the complement is outside it")
            check((a,1) in complement and (0,0) in complement,"chosen complement")
            contrasts+=1
    def apply(A,x):
        return ((A[0]*x[0]+A[1]*x[1])%3,(A[2]*x[0]+A[3]*x[1])%3)
    def motion(A,x):
        # Quotient by the first coordinate. The indicated splitting
        # need not intertwine this upper block triangular lift.
        return ((2*x[0]+x[1]+x[2])%3,)+apply(A,x[1:])
    def rank(rows):
        r=0
        rows=[list(x) for x in rows]
        for j in range(len(rows[0])):
            i=next((i for i in range(r,len(rows)) if rows[i][j]%3),None)
            if i is None:
                continue
            rows[i],rows[r]=rows[r],rows[i]
            for k in range(r+1,len(rows)):
                c=rows[k][j]*pow(rows[r][j],-1,3)
                rows[k]=[(x-c*y)%3 for x,y in zip(rows[k],rows[r])]
            r+=1
        return r
    all2=list(product(range(3),repeat=4))
    motions=[(0,0,0,0),(1,0,0,1),(0,1,0,0),(1,1,0,1),(2,0,1,2),(0,0,0,1)]
    V=list(product(range(3),repeat=2))
    for A,B,f in product(motions,motions,all2):
        if any(apply(B,apply(f,x))!=apply(f,apply(A,x)) for x in V):
            continue
        G={( (c,)+x,(e,)+apply(f,x)) for x,c,e in product(V,range(3),range(3))}
        check(len(G)==3**4 and all((motion(A,x),motion(B,y)) in G for x,y in G),
              "preimage of graph is a stable cut")
        graphs+=1
        I={y for x,y in G}
        check({(c,0,0) for c in range(3)}<=I and {y[1:] for y in I}=={apply(f,x) for x in V},
              "graph projection followed by quotient computes the image")
        check(len(I)==3**(1+rank([f[:2],f[2:]])),"rank of projected letter")
        projections+=len(G)
    ranks={A:rank((A[:2],A[2:])) for A in all2}
    for A,B in product(all2,repeat=2):
        K=[[A[2*i+j]*B[2*r+s]%3 for j,s in product(range(2),repeat=2)]
           for i,r in product(range(2),repeat=2)]
        check(rank(K)==ranks[A]*ranks[B],"rank of Kronecker product")
        products+=1
    print("68 noninvariant complements, stable graphs, projection pairs, rank products",
          contrasts,graphs,projections,products)


# Section 69. Matched pairs, anchor masses, normalized starts and aligned cutoffs.
def local_scalar_760():
    from math import comb

    def power_ceiling(p, x):
        v = F(1)
        while v < x:
            v *= p
        while v >= p*x:
            v /= p
        return v

    pairs = squares = grids = starts = windows = alignments = 0
    for alpha, beta in ((F(1,4), F(3,4)), (F(1), F(1)), (F(2,3), F(5,2)), (F(3), F(4))):
        slopes = [alpha+(beta-alpha)*j/6 for j in range(7)]
        for a, b in product(range(-7,8), repeat=2):
            matched = b >= (beta if a >= 0 else alpha)*a
            check(matched == all(b >= t*a for t in slopes) ==
                  all(-a >= -b/t for t in slopes), 'slope reflection')
            pairs += 1
            if not matched:
                continue
            for t, u, v in product(slopes, range(3), range(4)):
                for cut in (0, u, v, u+v):
                    check(b-cut >= t*(a-cut/alpha), 'matched anchor square')
                squares += 1
    for n in range(1,6):
        for weights in product((0, F(1,2), 1, 3), repeat=n-1):
            for w, eps in product(range(1,10), (F(1,6), F(1,11))):
                mass = max(w-sum(weights),0)+n*eps+sum(m-eps for m in weights)
                check(mass >= w+eps, 'mass of disjoint initial and test cells')
                grids += 1
    for p in (2,3,5,7):
        scales = [F(1,p)+F(j*(p-1),9*p) for j in range(1,9)]
        for q, qy in permutations(scales,2):
            k = 0 if q < qy else -1
            r = qy*p**(-k)/q
            check(1 < r < p and q*r == qy*p**(-k), 'seam delay')
            for d, v in product((-2, 0, F(1,3)), (F(1,5), F(2), F(-1,4))):
                for scale in (q,q*r):
                    check((scale*d+scale*v)/scale == d+v, 'normalized shift')
                    starts += 1
        for lam in {F(a,b) for a,b in product(range(1,17),repeat=2)}:
            h = power_ceiling(p,lam)
            if h == lam:
                continue
            i = p
            while True:
                j = int(i*(h/lam-1))+1
                if j < (p-1)*i:
                    break
                i *= p
            R = i*h
            check(lam*max(i,j) < R < lam*(i+j) and comb(i+j,i)%p != 0,
                  'no-carry witness and strict separation')
            if p == 2 and lam == F(3,2):
                check((i,j,R) == (2,1,4), 'binary example')
            windows += 1
        for s, theta, c, delta in product(scales, (F(1,3), F(1), F(9,4)),
                                           (F(1,9), F(1,2), F(1), F(5)),
                                           (F(1,p), F(2,3), F(1), F(7,6), F(p))):
            sp, cp = theta*s, theta*c*delta
            x, y = power_ceiling(p,c/s), power_ceiling(p,cp/sp)
            check((cp < theta*c or y >= x) and (cp > theta*c or y <= x),
                  'opposite orders for primary and dual letters')
            alignments += 1
    print('69: slope pairs, anchor squares, grid masses, normalized starts, '
          'no-carry witnesses, aligned cutoffs', pairs, squares, grids, starts, windows, alignments)


# Section 70. Projection strip, digit interpolation, paths, scaled ranks and placement errors.
def cube_motion_760():
    I, K, N = (F(3,5),F(9,10)), (F(1,10),F(1,5)), (F(27,100),F(2,5))
    alpha = (I[0]-N[1])/(I[0]-K[0])
    beta = (I[1]-N[0])/(I[1]-K[1])
    check((alpha,beta) == (F(2,5),F(9,10)), 'endpoints in projection figure')
    for j in range(10001):
        t = F(j,10000)
        lo,hi = [(1-t)*i+t*k for i,k in zip(I,K)]
        check((max(lo,N[0]) <= min(hi,N[1])) == (alpha <= t <= beta), 'projected strip')
    splits = digits = branches = ranks = moves = 0
    for s,e,f in product(range(3,10),range(1,8),range(1,8)):
        gamma = 1-F(1,s-1)
        vx,vy = [(1-gamma*w/(e+f))/s for w in (f,e)]
        check(0 < vx < F(1,s) and 0 < vy < F(1,s)
              and (s-1)*(vx+vy) == 1, 'complementary depths')
        check(1-s*vx == gamma*f/(e+f) and 1-s*vy == gamma*e/(e+f),
              'slopes on exchanged inputs')
        if s==3 and e==f:
            check(vx==vy==F(1,4), 'four summands')
        splits += 1
    for base,B in ((2,1),(2,3),(2,4),(3,2),(3,3),(4,2),(5,2)):
        L = base**B
        gamma = 1-F(1,L*(L-1).bit_length())
        for j in range(B):
            # Evaluate the Newton interpolant at every packed label.
            diff = [x//base**j % base for x in range(L)]
            coeff = []
            while diff:
                coeff.append(diff[0])
                diff = [b-a for a,b in zip(diff,diff[1:])]
            for x in range(L):
                z = F(0)
                for q in reversed(range(L)):
                    z = coeff[q]+z*F(x-q,q+1)
                check(z == x//base**j % base, 'digit polynomial')
                digits += 1
        for power in range(1,L):
            stack = [(power,0,F(1))]
            while stack:
                q,depth,bound = stack.pop()
                if q == 1:
                    check(depth <= (power-1).bit_length() and
                          bound == gamma**depth/power and bound >= F(1,L), 'branch bound')
                    branches += 1
                else:
                    for r in (q//2,q-q//2):
                        stack.append((r,depth+1,bound*gamma*r/q))
    # Compare separate tensor coordinates with the formula using their signed means.
    for d in (2,3):
        for ws in product(((0,1),(2,0,-1),(-1,1)),repeat=d):
            for lam in (F(1),F(1,3),F(3,7)):
                h = tuple(range(3,3+d))
                c = tuple(F(i+1,d+1) for i in range(d))
                f = prod(len(w) for w in ws)
                direct = sum(prod(lam*(h[i]+c[i]*w[i])/2 for i in range(d))
                             for w in product(*ws))
                by_axis = f*prod((h[i]+c[i]*F(sum(ws[i]),len(ws[i])))/2 for i in range(d))
                check(direct == lam**d*by_axis, 'scaled tensor rank')
                ranks += 1
    for n,t,lam,rel in product((4,7,15,30), (F(1,4),F(2,3),F(1)),
                               (F(1,3),F(1,2)), (-3,0,2)):
        left, right, z = F(1,4), F(1,4)+lam, F(1,2)
        for dm,dp in product((-1,0,1),repeat=2):
            err = t*lam/n
            yl = t*left+(1-t)*z+dm*err
            yr = t*right+(1-t)*z+dp*err
            lp = yr-yl
            check(0 <= yl < yr <= 1 and abs(lp-t*lam) <= 2*err, 'endpoint errors')
            check(t*lam*(1-F(3,n)) <= lp <= t*lam*(1+F(3,n)), 'both cutoff signs')
            for a,b in ((1,0),(0,1),(2,3)):
                inc = -left*a-(1-right)*b+lam*rel
                out = -yl*a-(1-yr)*b+lp*rel
                center = -z*a-(1-z)*b
                delta = t*inc+(1-t)*center-out
                check(delta == err*(dm*a-dp*b)+(t*lam-lp)*rel, 'placement signs')
                envelope = a+b+2*abs(rel)
                check(t*(inc-lam*envelope/n)+(1-t)*center <= out, 'source restriction')
                moves += 1
    print('70: strip points, depth pairs, interpolated digits, branches, scaled ranks, '
          'placement checks', 10001,splits,digits,branches,ranks,moves)


# Section 71. Fiber signs, graph projections at two successive boundaries and volume scaling.
def mobile_graphs_760():
    # Two complexes with differential (x,y) -> (y,0) over F_3.
    field = range(3)
    vectors = list(product(field,repeat=2))
    def d(x):
        return (x[1],0)
    def apply(f,x):
        a,b,c,h = f
        return ((a*x[0]+b*x[1])%3,(c*x[0]+h*x[1])%3)
    def plus(x,y,sign):
        return tuple((a+sign*b)%3 for a,b in zip(x,y))
    zero = (0,0)
    matrices = list(product(field,repeat=4))
    maps = tests = opposite = 0
    for f0,f1 in product(matrices,repeat=2):
        if not all(apply(f1,d(x))==d(apply(f0,x)) for x in ((1,0),(0,1))):
            continue
        maps += 1
        for x,y in product(vectors,repeat=2):
            v,w = d(x),plus(apply(f0,x),d(y),-1)
            check(d(v)==zero and plus(apply(f1,v),d(w),-1)==zero, 'fiber differential')
            opposite += plus(apply(f1,v),d(w),1)!=zero
            tests += 1
    check(0 < opposite < tests, 'fiber sign sensitivity')
    def length(n):
        k = 0
        while n > 1:
            check(n%3==0,'cardinality in ternary vector space')
            n //= 3
            k += 1
        return k
    graphs = volumes = 0
    for u,v in product(vectors,repeat=2):
        def first(t):
            return tuple(t*a%3 for a in u)
        def last(x):
            return sum(a*b for a,b in zip(v,x))%3
        if last(u):
            continue
        b = set(map(first,field))
        z = {x for x in vectors if last(x)==0}
        bp = set(map(last,vectors))
        check(b <= z, 'complex condition')
        # Independent extra coordinate in each source and target accounts for C_i.
        g0 = {((s,t),(r,*first(t))) for s,t,r in product(field,repeat=3)}
        g1 = {((s,*x),(r,last(x))) for s,r,x in product(field,field,vectors)}
        jm,jp = [{y for x,y in graph} for graph in (g0,g1)]
        check(jm=={(c,*x) for c,x in product(field,b)} and
              jp==set(product(field,bp)), 'targets of graph preimages')
        cohomology = length(len(z))-length(len(b))
        pj = length(len(jm)*len(jp))
        pp = length(len(field)*len(vectors)*len(field))
        check(pj == 2+length(len(b))+length(len(bp)) == pp-cohomology, 'boundary lengths')
        graphs += 1
        for dim in range(4,8):
            for denom in range(1,10):
                for num in range(1,denom+1):
                    if gcd(num,denom)!=1:
                        continue
                    nominal = cohomology*denom**dim
                    scaled = cohomology*num**dim
                    check(denom**dim*scaled == num**dim*nominal and
                          F(num,denom)**dim*nominal == scaled, 'cell volume')
                    volumes += 1
    print('71: chain pairs, fiber squares, detected opposite signs, graph pairs, volume tests',
          maps, tests, opposite, graphs, volumes)


# Section 72. Guard margins, negative signs, the triangle, the two spans and split kernels.
def triangles_760():
    margins = 0
    for den in range(1,7):
        for num in range(2*den+1,5*den+1):
            if gcd(num,den) != 1:
                continue
            rho = F(num,den)
            for s in range(1,8):
                low = int(rho*s/(rho-2))+1
                for n in range(low,low+5):
                    for x in range(n-s+1):
                        y = n-s-x
                        check(max(x,y)*rho/n >= rho*(n-s)/(2*n) > 1, 'guard margin')
                        margins += 1
    negatives = opposite = 0
    for m in range(2,8):
        for theta,f,j in product(range(m),repeat=3):
            residual = [(j*v+f*(-theta*v)) % m for v in range(m)]
            check((not any(residual)) == ((j-f*theta)%m==0), 'negative pair projection')
            opposite += (not any((j*v+f*theta*v)%m for v in range(m))) != (not any(residual))
            negatives += 1
    check(0 < opposite < negatives, 'negative sign sensitivity')
    contractions = 0
    for d in range(1,5):
        for x in product(range(-2,3),repeat=d):
            # Insert the diagonal tensor, then evaluate its dual slot on the last factor.
            data = [(i,i,j,x[j]) for i,j in product(range(d),repeat=2)]
            y = [0]*d
            for i,a,c,v in data:
                if a==c:
                    y[i] += v
            check(tuple(y)==x,'triangle contraction')
            contractions += 1
    def mm(x,y,*others):
        a,b,c,d = x
        r,s,t,u = y
        z = (a*r+b*t,a*s+b*u,c*r+d*t,c*s+d*u)
        return mm(z,*others) if others else z
    def inv(x):
        a,b,c,d = x
        check(a*d-b*c==1,'determinant')
        return (d,-b,-c,a)
    pool = [(1,k,0,1) for k in (-2,-1,0,1,2)]+[(1,0,k,1) for k in (-2,-1,1,2)]
    spans = swaps = 0
    for alpha,beta,bp in product(pool,repeat=3):
        gamma = mm(beta,alpha,inv(bp))
        e,d,rc = (1,2,3,5),(0,1,1,1),(1,0,2,1)
        dp = mm(inv(gamma),d,rc)
        left = mm(e,inv(bp))
        check(mm(gamma,dp)==mm(d,rc) and mm(gamma,bp)==mm(beta,alpha)
              and mm(left,bp)==e,'two commuting squares and top triangle')
        rb = mm(left,dp)
        check(mm(e,inv(alpha),inv(beta),d,rc)==rb,'span composite')
        swaps += mm(e,inv(beta),inv(alpha),d,rc)!=rb
        spans += 1
    check(0 < swaps < spans, 'span order sensitivity')
    kernels = 0
    # Two maps from F_3^2 to F_3. Compare the common kernel on tensors
    # with the independent span of all pure tensors of kernel vectors.
    vectors = list(product(range(3),repeat=2))
    def vanishes(f,x):
        return (f[0]*x[0]+f[1]*x[1])%3==0
    for f,g in product(vectors,repeat=2):
        common = {(a,b,c,d) for a,b,c,d in product(range(3),repeat=4)
                  if vanishes(f,(a,c)) and vanishes(f,(b,d)) and
                  vanishes(g,(a,b)) and vanishes(g,(c,d))}
        generated = {(0,0,0,0)}
        for u,v in product(vectors,repeat=2):
            if vanishes(f,u) and vanishes(g,v):
                t = tuple(x*y%3 for x,y in product(u,v))
                if t not in generated:
                    generated = {tuple((x+k*y)%3 for x,y in zip(w,t))
                                 for w in generated for k in range(3)}
        check(common==generated,'split kernels')
        kernels += 1
    print('72: margins, pair tests, sign changes, contractions, spans, order changes, tensor kernels',
          margins, negatives, opposite, contractions, spans, swaps, kernels)


# Section 73. Edge order, assigned targets, two zero widths, pole changes and support order.
def windows_760():
    from itertools import combinations
    sizes = triangles = forced = 0
    for m in range(51):
        path = [(m+20)*2**k for k in reversed(range(11))]
        for i in range(0,10,2):
            c,a,b = path[i:i+3]
            check(c==2*a==4*b and a%2==0 and m+6<c,'link lengths and even shift')
            sizes += 1
    kinds = ['BB','AB','AA','CA','CB','CC']
    for n in range(1,6):
        blocks = 'C'*(4*n)+'A'*(2*n)+'B'*n
        vertices = range(len(blocks))
        edges = list(combinations(vertices,2))
        assigned = {i:4*n+i//2 for i in range(4*n)}
        assigned.update({i:6*n+(i-4*n)//2 for i in range(4*n,6*n)})
        for j in range(4*n,7*n):
            check(list(assigned.values()).count(j)==2,'two critical vertices')
        def kind(e):
            return blocks[e[0]]+blocks[e[1]]
        def key(e):
            return (kinds.index(kind(e)),e[1] if kind(e) in ('CA','AB') else -e[1],e[0])
        for x,y,z in combinations(vertices,3):
            pattern = blocks[x]+blocks[y]+blocks[z]
            guard = (x,z) if pattern in ('CAA','ABB','CAB') else (x,y)
            check(max(((x,y),(x,z),(y,z)),key=key)==guard, 'guard last')
            if kind(guard) in ('CA','AB') and guard[1] <= assigned[x]:
                check(pattern in ('CAA','ABB') and y < assigned[x], 'earlier target zero')
                forced += 1
            triangles += 1
    check(forced and forced<triangles, 'constrained guard cases')
    poles = [0,0,0]
    for s2,c,jump,excess in product(range(-60,61),range(5),range(4),range(6)):
        s = F(s2,2)
        D = c+jump+1
        sj = max(2*s,s/2)+D+excess
        sp = sj-jump
        if s>0:
            check(sp >= 2*s+c,'source removal')
            poles[0] += 1
        elif sp<0:
            check(-s >= -2*sp+c,'target removal')
            poles[1] += 1
        else:
            check(s<=0<=sp,'increases only')
            poles[2] += 1
    check(all(poles),'both signs sampled')
    last = 0
    for d in (2,4,6,8):
        surviving = []
        for js in product((1,2,3),repeat=d):
            # One chart increase, the other one, or both with degree one.
            widths = [-7+7*j.bit_count() for j in js]
            if all(widths):
                surviving.append((sum(j==3 for j in js),widths))
        check(surviving==[(d,[7]*d)] and (-1)**d==1,'last free generator')
        last += 3**d
    tests = changed = 0
    def act(x,v):
        a,b,c,d = x
        return ((a*v[0]+b*v[1])%3,(c*v[0]+d*v[1])%3)
    def pair(x,y):
        return (x[0]*y[0]+x[1]*y[1])%3
    vectors = list(product(range(3),repeat=2))
    def scaled(a,u):
        return (a*u[0]%3,a*u[1]%3)
    lines = [(1,k) for k in range(3)]+[(0,1)]
    matrices = list(product(range(3),repeat=4))
    # Small supported subspaces: f,g range through two fixed lines,
    # p,q through scalar multiples of the selected two maps.
    for p,q in product(matrices,repeat=2):
        for u,v in product(lines,repeat=2):
            if pair(v,act(p,act(q,u))):
                continue
            check(not any(pair(scaled(a,v),act(p,act(q,scaled(b,u)))) for a,b in vectors),
                  'all multiples of an ordered product')
            tests += 1
            changed += bool(pair(v,act(q,act(p,u))))
    check(0<changed<tests,'sensitivity to order of factors')
    print('73: link sizes, triangles, constrained guards, pole cases, terms, ordered tests, swapped nonzeros',
          sizes, triangles, forced, poles, last, tests, changed)


# Section 74. Path lengths, nested bands, two interval maps and the top rank.
def ordered_marks_760():
    from math import comb
    # At each link take an extension of two truncated shift spaces.
    # An arbitrary off-diagonal map can cross the boundary only once.
    paths = sharp = 0
    for d,e in product(range(1,5),repeat=2):
        for seed in range(13):
            def advance(v,i):
                x,y = v[:d],v[d:]
                z = list(x[1:])+[0]
                for j in range(d):
                    if seed==0:
                        z[j] += y[0] if j==d-1 else 0
                    else:
                        z[j] += sum((seed*(i+1+j)+k+1)*t for k,t in enumerate(y))
                return [a%7 for a in z]+list(y[1:])+[0]
            for k in range(d+e):
                v = [int(j==k) for j in range(d+e)]
                for i in range(d+e-1):
                    v = advance(v,i)
                    if i+1>=e:
                        check(not any(v[d:]),'image in subdiagram')
                sharp += any(v)
                check(not any(advance(v,d+e-1)),'extension link count')
                paths += 1
    check(sharp>0,'shortening by one is not automatic')
    rows = 0
    for a,dl,du,width in product(range(9),range(2,6),range(2,6),range(1,17)):
        b = a+dl
        c = b+width
        z = c+du
        for n in range(b,c):
            check(set(range(n-1,n+2)).issubset(range(a,z)),'retained row')
            rows += 1
    # Degreewise projection to the lower summand. Use different bases in
    # the three copies so the chosen complements need not agree.
    field = range(5)
    maps = 0
    for r,s,t in product(field,repeat=3):
        for a,b in product(range(1,5), repeat=2):
            def cut(x,lo,hi,scale):
                return ((hi*scale*(x[1]-lo*x[0]))%5,
                        scale*(x[1]-lo*x[0])%5)
            # In ambient coordinates the lower line has basis (1,lo),
            # and an upper line of the target has basis (hi,1).
            if (1-s*s)%5==0:
                continue
            vectors = list(product(field,repeat=2))
            mu2 = {cut(x,r,s,a) for x in vectors}
            mu1 = {cut(x,s,t,b) for x in vectors}
            kernel1 = {x for x in vectors if cut(x,s,t,b)==(0,0)}
            check(kernel1=={(k,k*s%5) for k in field},'lower kernel')
            check(mu1=={(t*k%5,k) for k in field},'upper image')
            inverse = {cut(x,s,t,b):x for x in mu2}
            check(set(inverse)==mu1 and len(mu2)==len(mu1)==5,'image restriction')
            check(all(cut(inverse[y],s,t,b)==y for y in mu1),'section through second image')
            maps += 1
    ranks = 0
    for n,b,extra,dim in product(range(1,9),range(1,8),range(1,10),range(6)):
        h = b+extra
        ratio = F(h,b)
        direct = dim*sum((-1)**(n-j)*comb(n,j)*ratio**j for j in range(n+1))
        check(direct==dim*(ratio-1)**n and direct*b**n==dim*extra**n, 'top degree rank')
        ranks += 1
    print('74: paths, survive one shorter, rows, interval retractions, ranks',paths,sharp,rows,maps,ranks)


# Section 75. Cutoff precision, Laurent depth windows and finite compatible inverses.
def arch_budget_760():
    floors = zeros = boundaries = 0
    for lden in range(1,5):
        for lnum in range(lden,4*lden+1):
            if gcd(lnum,lden)>1:
                continue
            L = F(lnum,lden)
            for tden in range(1,6):
                for tnum in range(5*tden+1):
                    if gcd(tnum,tden)>1:
                        continue
                    T = F(tnum,tden)
                    b = (L*T)//1
                    check(-T <= -b/L <= -T+1 and b<=L*T<b+1, 'floored archimedean shift')
                    floors += 1
                    level = L*T
                    weights={u:-max(0,u)/L for u in range(-16,17)}
                    for i in range(-8,9):
                        for j in range(-8,9):
                            weight = weights[i-j]
                            if i>j+level:
                                check(j < i-b and weight<-T,'suffix outside output window')
                                zeros += 1
                            if i==j+level:
                                check(j==i-b and weight==-T,'boundary of suffix bound')
                                boundaries += 1
    check(boundaries>0,'strict versus non-strict threshold')
    # Model a split band by Laurent coefficients [a,c), and a cutoff
    # map by multiplication by 1-rX. Work on the canonical basis.
    composites = windows = 0
    for a,n,r in product(range(-5,3),range(1,9),(-2,-1,0,1,2)):
        c = a+n
        def mul(x):
            return [u-r*v for u,v in zip(x,[0]+x)]
        def inverse(x):
            result = [0]
            for u in x:
                result.append(u+r*result[-1])
            return result[1:]
        for i in range(a,c):
            x = [int(j==i) for j in range(a,c)]
            y = inverse(x)
            check(mul(y)==x and inverse(mul(x))==x, 'both inverse identities on a band')
            check(y==[r**(j-i) if j>=i else 0 for j in range(a,c)],'absolute depth coordinates')
            composites += 1
            for k in range(0,n+1):
                check(y[:k]==inverse(x[:k]), 'prefix projection')
                check(inverse([0]*k+x)==[0]*k+y, 'suffix inclusion')
                windows += 1
    print('75: floors, strict cuts, equality cases, two-sided tests, window pairs',
          floors, zeros, boundaries, composites, windows)


# Section 76. Rational shifted inverse squares, cutoffs on half-open intervals and a scalar decay check.
def res_decay_760():
    from math import ceil
    def mul(*xs):
        a,b,c,d = 1,0,0,1
        for p,q,r,s in xs:
            a,b,c,d = a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s
        return a,b,c,d

    def inv(a):
        p,q,r,s = a
        det = p*s-q*r
        return F(s,det),F(-q,det),F(-r,det),F(p,det)

    squares = tests = rates = short = 0
    for u,v,z,h in product(range(-2,3),range(-2,3),range(-2,3),range(1,6)):
        pa,pb,alpha = (1,u,0,1),(1,0,v,1),(1,z,z,1+z*z)
        g = mul(pa,inv(alpha))
        ad = mul(pb,alpha,inv(pa))
        vh = (1<<h,0,0,1<<h)
        sa = mul(vh,inv(pa))
        check(mul(g,alpha)==pa and mul(ad,g)==pb and
              mul(pb,alpha)==mul(ad,pa),'compensated transition square')
        check(mul(sa,g,alpha)==vh==mul(alpha,sa,g),'both pole increase composites')
        check(mul(inv(pb),ad)==mul(alpha,inv(pa)), 'order in finite band inverse')
        squares += 1

    for i in range(2,14):
        q = F(i,2)
        for j in range(i+1,i+9):
            r = F(j,2)
            for k in {2,i-1,i,(i+j)//2,j,j+1,j*5}:
                t = F(k,2)
                if t < 1:
                    continue
                check(ceil(t)/(t/2)<=4,'Betti bound for displayed cutoff')
                for a in {F(i-1,4),q/2,(q+r)/4,r/2,t/2,F(2*k+1,8)}:
                    direct = a<t/2 and q/2<=a<r/2
                    first = q/2<=a<min(t,r)/2
                    last = r/2<=a<t/2
                    check(direct==first and not(first and last),'reading and complementary step')
                    check((first or last)==(q/2<=a<t/2),'physical subdivision')
                    check(t>q or not direct,'lower endpoint')
                    check(t!=r or direct==(q/2<=a<r/2),'upper endpoint')
                    tests += 1
            for c,h in product((F(1,4),F(3,2),F(3)),range(25)):
                k = max(1,c*r)
                n = h/(c*r)
                check(-n<=-h/k and -h/(c*r/2)<=-h/k, 'rate after physical cutoff')
                if n<1:
                    check(0<=h/k<1,'constant slack at small increase')
                    short += 1
                else:
                    check(c*r*n==h,'precision parameter choice')
                rates += 1
    print('76: shifted squares, half-open tests, scalar rates, small increases',squares,tests,rates,short)


# Section 77. Coefficients of both formal inverse products, moving powers and depth inequalities in finite examples.
def entire_pair_760():
    def add(*xs):
        return tuple(map(sum,zip(*xs)))
    def neg(x):
        return tuple(-s for s in x)
    def mul(a,b):
        e,f,g,h = a
        p,q,r,s = b
        return e*p+f*r,e*q+f*s,g*p+h*r,g*q+h*s
    def bmul(a,b):
        return tuple(add(mul(a[i],b[j]),mul(a[i+1],b[j+2])) for i in (0,2) for j in (0,1))
    def conv(a,b,k):
        pieces = [bmul(a[i],b[k-i]) for i in range(k+1)]
        return tuple(add(*blocks) for blocks in zip(*pieces))

    I,Z = (1,0,0,1),(0,)*4
    U,O = (I,Z,Z,I),(Z,)*4
    products = shifted = overlap = norm = ranges = 0
    # H here is arbitrary, not a summed analytic series. No inversion at a singular scalar.
    for u,v,z in product(range(-2,3),range(-1,2),range(-1,2)):
        f,fi = (1,u,0,1),(1,-u,0,1)
        y = (v,2,z,1)
        b = mul(f,mul(y,fi))
        check(mul(f,y)==mul(b,f),'intertwining')
        kmax = 20
        yp,bp,h = [I],[I],[Z]
        a,c = [(I,Z,f,I)],[(I,Z,neg(f),I)]
        for k in range(1,kmax+1):
            yp.append(mul(y,yp[-1]))
            bp.append(mul(b,bp[-1]))
            h.append((k+u,-k*k,z*k+v,1-k))
            a.append((neg(y) if k==1 else Z, add(mul(y,h[k-1]),neg(h[k])),
                      Z,add(bp[k],neg(mul(f,h[k])))))
            c.append((add(yp[k],neg(mul(h[k],f))),add(h[k],neg(mul(h[k-1],b))),
                      Z,neg(b) if k==1 else Z))
        for k in range(kmax+1):
            check(conv(a,c,k)==conv(c,a,k)==(O if k else U),'formal inverse pair at order k')
            products += 2
            for i,j in product(range((k+3)//4,2*k//5+1),repeat=2):
                m = k-i-j
                lhs = add(mul(yp[k-j],h[j]),neg(mul(h[i],bp[k-i])))
                rhs = add(mul(add(yp[i],neg(mul(h[i],f))),mul(yp[m],h[j])),
                          mul(mul(h[i],bp[m]),add(mul(f,h[j]),neg(bp[j]))))
                check(m>=0 and lhs==rhs,'power exchange with both return errors')
                shifted += 1
    for k in range(12,1025):
        check((k+3)//4<=k//3<=2*k//5 and (k+3)//4<=2*(k-1)//5,'consecutive index windows')
        overlap += 1
    # exp(-a)=1/4. Check both linear offset inequalities and the resulting weight estimate.
    for n,off in product(range(1,17),range(-2,3)):
        if n+off<1:
            continue
        s,r,g,bn = F(1,(12+n)**2),F(1,(12+n+off)**2),F(1,8),n+1
        check(2*s*bn<1 and r/s>F(1,2) and (1+g)/4+g<F(1,2),'linear constants')
        for d,p in product((0,1,4,9,16,64,256),repeat=2):
            loss = max(0,d-F(p,4))
            check(s*d-r*p-F(loss,bn)<=-g*s*(d+p),'linear rescaling')
            norm += 1
    # M=2^k, B=1, a=log(4), c=log(2), so cB<a exactly.
    for k,bn,d,i in product(range(1,13),(1,2,9),range(0,21,4),(0,1,2,11,64,8192)):
        M = 2**k
        left = -F(i,M)-F(max(0,d-F(i,4**k)),bn)
        check(left<=-F(d,bn)-F(i,2*M),'finite-prefix composite depth bound')
        ranges += 1
    print('77: ordered convolution products, power shifts, overlaps, linear and prefix tests',
          products,shifted,overlap,norm,ranges)


# Section 78. Terminating binary digits, signed time differences, carries and exponential coefficients.
def clock_arrow_760():
    from math import factorial, floor
    digits = carries = ends = twists = bounds = 0
    def digit(u,l):
        return floor((2**l)*u)-2*floor((2**(l-1))*u)
    for x,m in product([F(i,b) for b in (3,4,5,8,11) for i in range(-23,24)],range(6)):
        if abs(x)>=2**m:
            continue
        u = (x+2**m)/2**(m+1)
        for k in range(1,9):
            last = k+m+1
            xs = [digit(u,l) for l in range(1,last+1)]
            check(set(xs)<={0,1},'digit values')
            value = 2**(m+1)*sum(F(b,2**l) for l,b in enumerate(xs,1))-2**m
            check(value==F(floor(x*2**k),2**k) and xs[-1]==floor(x*2**k)%2,
                  'signed truncation and parity')
            if x*2**k==floor(x*2**k):
                check(value==x and not any(digit(u,i) for i in range(last+1,last+5)),
                      'terminating representation')
                ends += 1
            digits += 1
    for i,j,k in product(range(-12,13),range(-12,13),range(1,8)):
        a,b = F(i,6)*2**k,F(j,10)*2**k
        x,y,z = map(floor,(a+b,a,b))
        carry = x-y-z
        bits = [v%2 for v in (x,y,z)]
        check(carry in (0,1) and carry==floor(a-y+b-z) and
              2*carry==1-prod(1-2*t for t in bits),'carry from three parities')
        carries += 1
    def expcoef(t,n):
        return t**n/factorial(n)
    for y,a,b,n in product((F(-1),F(1,7),F(3,2)),(F(-1,3),F(0),F(3,4)),
                           (F(7,11),F(-1,5)),range(13)):
        v = F(2,5)
        comp = sum(expcoef(b-a,n-i)*expcoef(a-y,i) for i in range(n+1))
        triv = sum(expcoef(v-a,n-i)*expcoef(a-y,i) for i in range(n+1))
        check(comp==expcoef(b-y,n) and triv==expcoef(v-y,n),'twist and trivialization signs')
        twists += 1
    for cap,q in product((F(1,5),F(1),F(21,4)),range(1,29)):
        p = 0
        while q*cap>=2**p:
            p += 1
        check(F(99,10)-q*cap/2**p>F(89,10),'total time after subdivision')
        bounds += 1
    print('78: digit tests, terminating cases, carries, twists, lower bounds',
          digits,ends,carries,twists,bounds)


# Section 79. Finite-support shift rows, projection signs, shears, grade gaps and prefix budgets.
def prefix_residue_760():
    def reading(y):
        return sum(F(x,2**j) for j,x in enumerate(y))
    def shift(x):
        return [0]+list(x)
    rows = cancelled = invariants = shear = detected = gaps = prefixes = 0
    for x in product((-1,0,1),repeat=5):
        sx = shift(x)
        y = [v-2*w for v,w in zip([*x,0],sx)]
        check(reading(y)==0,'row kills 1-2S')
        for i in range(len(y)):
            tail = -sum(F(y[j],2**(j-i)) for j in range(i+1,len(y)))
            check(tail==[*x,0][i],'prefix inverse on image by the tail alone')
            cancelled += 1
        yy = y.copy()
        yy[-1] += x[0]-3*x[2]
        for i in range(len(yy)):
            lhs = sum(2**(i-j)*yy[j] for j in range(i+1))
            tail = -sum(F(yy[j],2**(j-i)) for j in range(i+1,len(yy)))
            check(lhs==tail+2**i*reading(yy),'arbitrary finite residue term')
            rows += 1
    # i(x)=(x,0), G(b)=a*b0+u*b1, F(x)=a*x, s(w)=(0,w).
    for a,u,r,x,w in product(range(-2,3),repeat=5):
        p = r-u*w
        check((r+a*x)-(a*x+u*w)==p,'r-Gb independent of representative')
        check(a*x-(a*(x-w)+u*w)==a*w-u*w,'marked column with lift (w,-w)')
        detected += ((r+a*x)+(a*x+u*w)!=r+u*w)
        invariants += 1
        check(p+u*w==r and (r+u*w)-u*w==r,'shear and inverse')
        shear += 1
    # A one-step shift raises every positive grade, and k shifts create k initial zero grades.
    for width in range(1,15):
        for j in range(width):
            v = [int(j==i) for i in range(width)]
            for k in range(width+1):
                check(not any(v[:k]) and v==[int(i==j+k) for i in range(width)],'gap through k')
                gaps += 1
                v = shift(v)[:width]
    for o,h,c in product(range(-5,6),range(1,15),range(1,5)):
        e = o+h
        for j in range(o,e+h+1):
            check(F(j-o,c*h)-F(max(0,j-e),c*h)<=1,'replacing e by o')
            prefixes += 1
    print('79: shift rows, tail recoveries, representatives, shears, reversed signs detected, gaps, budgets',
          rows,cancelled,invariants,shear,detected,gaps,prefixes)


# Section 80. Determinant sign on the negative line, two-periodic boundary cancellation and graph shear in small spaces.
def connective_vol_760():
    def det(cols):
        total = 0
        for p in permutations(range(len(cols))):
            inversions = sum(t>u for i,t in enumerate(p) for u in p[i+1:])
            total += (-1)**inversions*prod(cols[j][r] for j,r in enumerate(p))
        return total
    invertible = distinct = cancellation = graph = off = 0
    for p,q,r,s in product(range(-2,3),repeat=4):
        sign = p*s-q*r
        if not sign:
            continue
        # Q^1 has one boundary coordinate, plus a two-dimensional space of classes.
        # B^0 has two new coordinates, followed by the original even coordinate.
        def even(w):
            return (w[2],0,0)
        def odd(w):
            return (p*w[1]+q*w[2],r*w[1]+s*w[2],0)
        for x in [(1,0,0),(0,1,0),(0,0,1)]:
            check(odd(even(x))==(0,0,0)==even(odd(x)),'both differential squares')
            cancellation += 1
        check(det([odd((0,1,0)),odd((0,0,1)),(0,0,1)])==sign,'boundary basis and connecting map')
        # Ordinary pushforward scales by 1/|det|, dualizing this line reverses the ratio.
        for density in (F(2,3),F(1),F(5,2)):
            new = density/abs(sign)
            check(density/new==abs(sign),'positive determinant factor')
        invertible += 1
        distinct += abs(sign)!=1

    # Columns in order B_h, B_e, quotient component, N_h, N_e.
    for a,u,b,c,g in product(range(-2,3),range(-2,3),range(-2,3),range(-2,3),(-1,1)):
        h = (1,0,0,u,0)
        dh = (a,g+b*u,c*u,0,u)
        rest = [(0,0,1,0,0),(0,0,0,1,0),(0,b,c,0,1)]
        def shear0(z):
            x,y,e,s,t = z
            return x,y-b*t,e-c*t,s,t
        changed = [shear0(z) for z in [h,dh,*rest]]
        check(changed==[h,(a,g,0,0,u),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)],'shear cancels vu')
        check(det([h,dh,*rest])==g==det(changed),'graph frame determinant')
        graph += 1
        off += (b*u!=0 or c*u!=0)
    print('80: invertible periods, nonunit factors, differential tests, graph shears, nonzero errors removed',
          invertible,distinct,cancellation,graph,off)


# Section 81. Finite digit, projection and translation identities only.
def grid_tests_760():
    from collections import Counter
    from itertools import combinations
    selectors = pairs = indicator_checks = ri = 0
    for p in (2, 3, 5):
        digits = list(product(range(p), repeat=4))
        indices = {d: sum(x*p**i for i, x in enumerate(d)) for d in digits}
        def dot(u, v):
            return sum(x*y for x, y in zip(u, v)) % p
        patterns = {(sum(d) % p,) + tuple((sum(d)-x) % p for x in d) for d in digits}
        check(len(patterns) == p**4, "digit reconstruction")
        for a in digits:
            if sum(bool(x) for x in a) < 3:
                continue
            bins = [[] for _ in range(p)]
            for d in digits:
                bins[dot(d, a)].append(d)
            for b, group in enumerate(bins):
                selectors += 1
                check(len(group) == p**3, "density")
                if p == 2 and a == (1, 1, 1, 0) and b == 0:
                    listed = sorted(indices[d] for d in group)
                    check(listed == [0, 3, 5, 6, 8, 11, 13, 14] and sum(listed) == 60
                          and sum(z*z for z in listed) == 620, "Wright example")
                for i, j in combinations(range(4), 2):
                    freq = Counter((d[i], d[j]) for d in group)
                    check(len(freq) == p*p and set(freq.values()) == {p}, "digit pair")
                    pairs += 1
                for k in range(3):
                    total = sum(v**k for v in indices.values())
                    value = sum(indices[d]**k for d in group)
                    check(value*p == total and (total-value)*p == (p-1)*total, "moments")
    # Independent bit patterns in the first and second blocks.
    for mask in range(1 << 16):
        for j in range(16):
            result = 0
            for block, bits in enumerate((mask, 65535-mask)):
                is_member = (bits >> j) & 1
                coset = ((j & 1) + ((j >> 1) & 1) + ((j >> 2) & 1)) % 2
                b = (coset+1-is_member) % 2
                check((coset == b) == bool(is_member), "variable hyperplane")
                result += int(coset == b)
                indicator_checks += 1
            check(result == 1, "complements")
    # Weyl operators X^a Z^b acting on the standard basis over Q(i) for D=4.
    for dimension in (2, 4):
        D = dimension
        root = (1j)**(4//D)
        ops = [[(u, (u+a) % D, root**(b*u)) for u in range(D)]
               for a, b in product(range(D), repeat=2)]
        for i, first in enumerate(ops):
            for j, second in enumerate(ops):
                inner = sum(c.conjugate()*h for (u, v, c), (_, t, h)
                            in zip(first, second) if v == t)
                check(inner == D*(i == j), "Hilbert-Schmidt")
                ri += 1
        seed = list(range(1, D+1))
        h = [[0j for _ in seed] for _ in seed]
        for op in ops:
            for u, v, c in op:
                for x, y, t in op:
                    h[v][y] += c*t.conjugate()*seed[u]*seed[x]
        scale = D * sum(x*x for x in seed)
        check(all(h[i][j] == scale*(i == j) for i, j in product(range(D), repeat=2)),
              "sum of translates")
    print("81: affine selectors, digit pairs, two-block memberships, operator pairs", selectors,
          pairs, indicator_checks, ri)


# Section 82. Word multiplication, rescaling, localized masks and box parameters.
def hodge_lift_tests_760():
    trials = differing = zeros = 0
    words = ["", "u", "v", "uu", "uv", "vu", "vv"]
    def mul(x, y):
        return {w: sum(x[w[:i]]*y[w[i:]] for i in range(len(w)+1)) for w in words}
    one = {w: int(not w) for w in words}
    for x, y, xy, yy in product(range(-3, 4), repeat=4):
        H = dict(one, u=x, v=y, uv=xy, vv=yy)
        H0 = {k: h*int("u" not in k) for k, h in H.items()}
        inv = dict(one, v=-y, vv=y*y-yy)
        check(mul(H0, inv) == mul(inv, H0) == one, "word inverse")
        left, right = mul(inv, H), mul(H, inv)
        check(left["uv"] == xy and right["uv"] == xy-x*y, "side of multiplication")
        check(mul(right, H0) == H, "right correction")
        check(all(not H[k] for k in words if "u" in k) ==
              all(not right[k] for k in words if "u" in k), "vanishing")
        trials += 1
        differing += left["uv"] != right["uv"]
        zeros += (xy == x*y)
    parameters = 0
    for i in range(3, 18):
        N = 2**i
        n, d, s, r, w = N//8, N, N, N**29, 2*N**29
        m = L = g = N**30
        t = L//2+s
        e = N**18
        c, u, delta = F(1, N**4), F(1, N**5), F(1, N**300)
        ep = u
        d_prime, d2 = N**10, ep*N**10
        d1, p_prime = d_prime-d2, N**5-1
        check(d1 == p_prime*d2 and p_prime*u <= 1, "mixed exponent")
        dp, up = N**6*delta, (1+2*ep)*u
        rem = (1+5*ep)*u - dp - up
        check(rem == 3*F(1, N**10)-F(1, N**294), "joint depth")
        # The elementary strict lower bound log 2 > 2/3 suffices.
        check(21-F(2, 3)*e*rem <= -N**8 and N**8 >= 10*N**6, "rates")
        check(1+7*ep+2*F(1, N**120) <= 1+8*ep, "codimensions")
        check((N+4*c)/(10*N**6)+delta/dp+u/up < 1, "mask threshold")
        check(8*ep*N+2*c == 10*c, "rank bound")
        check(2*e <= L//2 and t-s == L//2, "output scale")
        check(L//2+N**22 <= t+r//n and L//2-N <= t-n, "box widths")
        check(n <= d <= r <= w and n*w == L//4 <= g and
              n <= s <= m-n and s+n <= t <= L-n*w, "final parameters")
        parameters += 1
    # A scalar coordinate of the sector relabelling, for independent choices of lift.
    changes = 0
    for M, D in product((8, 16, 32), (2, 4, 8)):
        for j, shift, h in product(range(M), range(-2*D, 2*D+1), range(-3, 4)):
            jj = (j-h) % M
            check((D*jj+shift+D*h) % M == (D*j+shift) % M, "period relabelling")
            changes += 1
    print("82: word products, unequal orders, cancelled uv, scales, period relabellings",
          trials, differing, zeros, parameters, changes)


# Section 83. Rational witness, complex structure signs, ranks and interval identities.
def period_graph_checks_760():
    x, y = F(-4), F(6)
    check(y*y == x**3-25*x == 36, "point on Y")
    slope = (3*x*x-25)/(2*y)
    xx = slope**2 - 2*x
    yy = slope*(x-xx) - y
    check(slope == F(23, 12) and xx == F(1681, 144) and xx.denominator > 1, "tangent")
    check(yy**2 == xx**3-25*xx, "second point")
    signs = graphs = widths = 0
    def J(t):
        return -t[1], t[0]
    def neg(t):
        return -t[0], -t[1]
    for t in product(range(-4, 5), repeat=2):
        s = neg(J(t))
        check(neg(t) == neg(J(s)) and J(J(t)) == neg(t), "i-stable graph")
        for p, q in product(range(-3, 4), repeat=2):
            def h(z):
                return p*z[0]+q*z[1]
            def f(z):
                return h(J(z)), h(z)
            check(f(J(t)) == J(f(t)), "complex linearity and imaginary part")
            signs += 1
        graphs += 1
    for b, width, a, c, tau, dim in product(range(1, 6), range(14, 22),
                                             (1, 2), (3, 4), range(1, 5), range(1, 5)):
        drop = tau*(c-a)
        shift = c*dim*(dim-1)//2
        rank = lambda w: F(dim*w+shift, b)
        check(rank(width)-rank(width-drop) == dim*F(drop, b), "rank subtraction")
        for nu in range(1, tau):
            check(rank(width)-rank(width-nu*(c-a))+F(dim*(tau-nu)*(c-a), b)
                  == dim*F(drop, b), "shortening")
        widths += 1
    print("83: slope, x(2P), y(2P), graphs, additive forms, widths",
          slope, xx, yy, graphs, signs, widths)


# Section 84. Signs of periods, changes of representative, split corrections and low readings.
def corrected_periods_760():
    def det(x, y):
        return x[0]*y[1]-x[1]*y[0]
    def mul(a, x):
        return a*x[0], a*x[1]
    def add(x, y):
        return x[0]+y[0], x[1]+y[1]
    orientations = reps = zero = tests = 0
    for n in range(1, 19):
        # Compare the sign after extracting (2*pi)^n.
        factor = (-1j)**n
        vec = factor * (1j if n % 2 else 1)
        line = (-1j)**(n-1 if n % 2 else n)
        check(vec.imag == 0 == line.imag and abs(vec) == abs(line) == 1, "real periods")
        orientations += 1
    vectors = list(product(range(-2, 3), repeat=2))
    for x, y in product(vectors, repeat=2):
        if x == (0, 0):
            continue
        check(det(mul(-1, x), mul(-1, y)) == det(x, y), "two signed columns")
        for a in (F(-3, 2), -1, 0, 1, F(7, 3)):
            z = add(mul(-1, y), mul(a, x))
            check(det(x, z) == -det(x, y), "Deligne lift")
            scale = F(y[0], x[0]) if x[0] else F(y[1], x[1])
            check((det(x, z) == 0) == (mul(scale, x) == y), "real class")
            zero += not det(x, z)
            reps += 1
    for r, b, m in product(vectors, vectors, range(-3, 4)):
        # Here r models iota X', b models xi, and diff models the Betti component.
        def F0(u):
            return (u[0]+m*u[1], u[0]-u[1])
        res = F0(r)
        diff = add(r, mul(-1, b))
        check(add(res, mul(-1, F0(diff))) == F0(b), "corrected residue")
        if r == (0, 0):
            check(res == (0, 0) and mul(-1, F0(diff)) == F0(b), "split positive sign")
        tests += 1
    bands = 0
    for t in range(1, 25):
        for w in range(1, 7):
            intervals = [(20+t+k, 21+t+k) for k in range(-t, 0)]
            check(intervals[0][0] == 20 and intervals[-1][1] == 20+t, "endpoints")
            check(all(r == l for (_, r), (l, _) in zip(intervals, intervals[1:])), "no gaps")
            for tau in range(w, w+4):
                for j in range(1, w+1):
                    check(tau+1-1 == tau and min(tau, j) == j, "edge and jump thickness")
                    bands += 1
    print("84: Tate signs, Deligne changes, zero classes, corrections, thicknesses",
          orientations, reps, zero, tests, bands)


# Section 85. Depth evaluation, commuting multipliers, shears and determinant powers.
def differential_actions_760():
    def act(a, x):
        u, v = a
        s, t = x
        return u*s-v*t, v*s+u*t
    def evaluate(w):
        return tuple(sum(F(x[i], 2**k) for k, x in enumerate(w)) for i in (0, 1))
    def mul(a, b):
        return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)
    def det(a):
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    def valuations(q):
        n = abs(q.numerator)
        d = q.denominator
        p = 2
        while max(n, d) > 1:
            r = 0
            while n % p == 0:
                n //= p
                r += 1
            while d % p == 0:
                d //= p
                r -= 1
            if r:
                yield p, r
            p += 1
    # Model the depth identity in one complex sector over Q(i).
    vectors = list(product(range(-1, 2), repeat=2))
    multipliers = [(F(2, 3), F(-3, 2)), (0, 1), (2, -4)]
    tests = powers = layers = 0
    for w in product(vectors, repeat=3):
        x = evaluate(w)
        check(evaluate([x, (0, 0), (0, 0)]) == x, "right inverse")
        for a, b in product(multipliers, repeat=2):
            y = act(a, act(b, x))
            check(y == act(b, act(a, x)), "commutation")
            check(y == evaluate([act(act(a, b), z) for z in w]), "depth composition")
            tests += 1
    for t in range(-5, 6):
        if t:
            a = ((0, t), (1, 0))
            check(mul(a, a) == ((t, 0), (0, t)), "quadratic twist action")
            powers += 1
    for u, v, r in product(range(-3, 4), repeat=3):
        for a in [F(-2, 3), F(3, 4), F(-5, 2), F(1)]:
            h = mul(((1, u), (0, 1)), ((1, 0), (v, 1)))
            m = mul(mul(h, ((1, r), (0, 1))), ((a, 0), (0, 1)))
            check(det(m) == a, "elementary factorization")
            for k in (1, 2, 3):
                q = det(m)**k
                check(dict(valuations(q)) == {p: k*z for p, z in valuations(a)}, "power")
                check(abs(q)*prod(F(p)**(-z) for p, z in valuations(q)) == 1, "local product")
                layers += 1
    print("85: depth products", tests, "squares", powers, "determinant powers", layers)


# Section 86. Analytic comparison, growth inequalities, common coordinates and local shifts.
def marked_torsion_tests_760():
    def multiply(a, b):
        return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)
    unit = ((1, 0), (0, 1))
    pivots = singular = decay = coordinates = volumes = 0
    for f in (F(-5, 3), F(7, 4), F(1), F(-1)):
        for w in (F(k, 4) for k in range(-8, 9)):
            q = 1-w
            # Scalar intertwiner, with H=w/(f*q) away from q=0.
            d = ((q, -w/f), (f, 1))
            inv = ((1, w/f), (-f, q))
            if q:
                h = w/(f*q)
                check(d == ((q, -q*h), (f, 1/q-f*h)), "first formal matrix")
                check(inv == ((1/q-h*f, h*q), (-f, q)), "second formal matrix")
            else:
                singular += 1
            check(multiply(d, inv) == multiply(inv, d) == unit, "analytic continuation")
            check(d[0][0]*d[1][1]-d[0][1]*d[1][0] == 1, "unit determinant")
            check(multiply(d, ((1,), (0,))) == ((q,), (f,)), "mapping fiber input")
            check(multiply(((0, 1),), inv) == ((-f, q),), "mapping fiber output")
            pivots += 1
    for B, b, j, k in product(range(1, 9), range(1, 6), range(1, 9), range(31)):
        root = F(k, 2)
        s, t = F(1, b), F(j, 3)
        check(2*root-root**2/B <= -root+F(9*B, 4), "unweighted depth")
        check(t*root-s*root**2 <= t**2/(4*s), "growth inclusion")
        decay += 1
    for a, b, c, d in product(range(-2, 3), repeat=4):
        det = a*d-b*c
        if not det:
            continue
        M = ((a, b), (c, d))
        L = ((F(d, det), F(-b, det)), (F(-c, det), F(a, det)))
        check(multiply(L, M) == unit, "period left inverse")
        for x, y in ((1, 0), (0, 1), (4, -3), (-1, 7)):
            alpha, beta = multiply(L, ((x,), (y,)))
            ext = ((a, b, x), (c, d, y))
            check(multiply(ext, ((-alpha[0],), (-beta[0],), (1,))) == ((0,), (0,)),
                  "common rational relation")
            coordinates += 1
    # Work multiplicatively with exp(rho) and exp(tau).
    for m in product(range(-2, 3), repeat=3):
        finite = [F(p)**(-v) for p, v in zip((2, 3, 5), m)]
        for real, determinant in product((F(2), F(3, 5), F(1, 2)), (F(-4), F(2, 7))):
            volume = abs(determinant)/prod(finite)
            full = (real*abs(determinant))**2
            check(full/volume**2 == (real*prod(finite))**2, "twice the shift in (86.2)")
            volumes += 1
    print("86: pivots", pivots, "including singular", singular, "depth pairs", decay,
          "coordinates", coordinates, "shift checks", volumes)


# Section 87. Circle powers and normalized Fricke identities for small discriminants.
def fricke_tests_760():
    def mul(a, b):
        return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)
    def translate(t):
        return ((1, t), (0, 1))
    def fricke(n):
        return ((0, -1), (n, 0))
    def scale(n, a):
        return tuple(tuple(n*x for x in row) for row in a)
    circles = local = matrices = 0
    for j in range(25):
        for sign in (-1, 1):
            value = (sign/1j)**j
            check(value**4 == 1 and (-1j)**(4*j) == 1, "local volume rotation")
            circles += 1
    for p in (7, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97, 113):
        eps = 1 if p % 8 == 1 else -1
        check((p-eps) % 8 == 0, "condition at two")
        squares = {(u*u) % p for u in range(1, p)}
        def chi(u):
            if not (u % p):
                return 0
            return 1 if u % p in squares else -1
        for N in (2, 4, 8, 9, 12, 15, 20, 24, 25, 27, 30, 32, 45, 50):
            if any((p-eps) % r for r in (3, 5) if N % r == 0):
                continue
            d = p*eps
            check(d % 8 == 1 and all(d % r == 1 for r in (3, 5) if N % r == 0),
                  "splitting at bad places")
            check(chi(-N)*eps == 1, "positive sign")
            images = set()
            for a in range(1, p):
                b = next(t for t in range(1, p) if (a*N*t+1) % p == 0)
                images.add(b)
                gamma = (((1+a*N*b)//p, a), (N*b, p))
                check(gamma[0][0]*p-gamma[0][1]*gamma[1][0] == 1 and
                      gamma[1][0] % N == 0, "Gamma0")
                left = mul(translate(F(a, p)), fricke(N*p*p))
                right = scale(p, mul(mul(gamma, fricke(N)), translate(F(b, p))))
                check(left == right and chi(a) == chi(-N)*chi(b), "Fricke identity")
                matrices += 1
            check(len(images) == p-1 and chi(p) == 0, "permutation and omitted coefficient")
            local += 1
    print("87: fourth powers", circles, "split and sign tests", local, "Fricke identities", matrices)


# Section 88. Cancellation in a long exact sequence and translated disk means.
def disk_tests_760():
    from math import comb
    def chi(lengths):
        return sum(x if i % 2 == 0 else -x for i, x in enumerate(lengths))
    def mean(k, c, t):
        # Average of |z|^(2k) over a disk with center c and radius t.
        return sum(F(comb(k, j)**2, j+1) * c**(2*k-2*j)*t**(2*j) for j in range(k+1))
    cancellations = averages = bounds = 0
    for r in range(1, 5):
        for data in product(range(3), repeat=7):
            # Each term has length incoming image plus outgoing image.
            # The incoming and outgoing images at F_+^r have lengths divisible by r.
            out = [0]+[v*r if j % 3 in (0, 2) else v for j, v in enumerate(data)]+[0, 0]
            sizes = [a+b for a, b in zip(out, out[1:])]
            plus = [v//r for v in sizes[0::3]]
            check([v*r for v in plus] == sizes[0::3], "Tate multiplicities")
            marked, abelian = sizes[1::3], sizes[2::3]
            check(chi(marked) == chi(abelian)+r*chi(plus), "long exact sequence")
            cancellations += 1
    for k, c in product(range(1, 7), range(-4, 5)):
        old = c**(2*k)
        for j in range(1, 11):
            current = mean(k, F(c), F(j, 10))
            check(old <= current <= mean(k, F(c), F(1)), "area mean")
            old = current
            averages += 1
    for a in range(-15, 16):
        for H in range(max(1, 3*abs(a)), 100):
            check(F(H, 3) <= F(H+a, 2), "translated disks")
            check(F(4, 9) <= F((H+a)**2, H**2) <= F(16, 9), "change of normalization")
            bounds += 1
    print("88: Euler cancellations", cancellations, "disk means", averages,
          "translated disk bounds", bounds)


# Section 89. Volume path signs, rank cancellations, the Weierstrass discriminant.
def relative_loop_tests_760():
    a1, a2, a3, a4, a6 = 0, 1, 1, -2, 0
    b2, b4, b6 = a1**2+4*a2, 2*a4+a1*a3, a3**2+4*a6
    b8 = a1**2*a6+4*a2*a6-a1*a3*a4+a2*a3**2-a4**2
    discr = -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
    check(discr == 389 and -4 == -1*2**2, "coefficients and twist class")
    loops = moments = repeated = 0
    # Work in additive coordinates on volume lines. The local square fixes h.
    for a, b, x, y, k in product(range(-3, 4), repeat=5):
        h = k+x-y
        rhoX, rhoY = a-x, b-y
        check(x+k-y-h == 0, "local square")
        check(a+k-b-h == rhoX-rhoY, "clockwise path")
        loops += 1
    for ranks in product(range(4), repeat=3):
        for coeff in product(range(-3, 4), repeat=3):
            if sum(coeff) or sum(x*r for x, r in zip(coeff, ranks)) or not any(coeff):
                continue
            pos, neg = [tuple(max(0, c*t) for c in coeff) for t in (1, -1)]
            check(sum(pos) == sum(neg), "lengths")
            check(sum(x*r for x, r in zip(pos, ranks)) == sum(x*r for x, r in zip(neg, ranks)),
                  "equal product ranks")
            local = [F(5, 7), F(3, 2), F(7, 4)]
            ratio = prod(v**c for v, c in zip(local, coeff))
            for b in [F(7, 3), F(3, 4)]:
                full = prod((v*b**r)**c for v, c, r in zip(local, coeff, ranks))
                check(full == ratio, "torus factors")
                for d in (1, 2, 4):
                    check(prod((v*b**r)**(c*d) for v, c, r in zip(local, coeff, ranks))
                          == ratio**d, "repeated lists")
                    repeated += 1
            moments += 1
    check(sum(c*r for c, r in zip((1, 1, -2), (2, 0, 1))) == 0, "example rank balance")
    print("89: discriminant", discr, "loops", loops, "balanced triples", moments,
          "repetitions", repeated)


# Section 90. Mean values on low-degree harmonic polynomials, and atomic cancellations.
def harmonic_germ_tests_760():
    def shifts(r):
        return ((r, 0), (-r, 0), (0, r), (0, -r))
    def harmonic(x, y):
        return (1, x, y, x*x-y*y, 2*x*y, x**3-3*x*y*y, 3*x*x*y-y**3)
    centers = atoms = 0
    for x, y, p, q in product(range(-3, 4), range(-3, 4), range(1, 6), range(1, 5)):
        z = harmonic(x, y)
        def averaged(s, t):
            terms = [harmonic(x+a+c, y+b+d) for a, b in shifts(s) for c, d in shifts(t)]
            return tuple(F(sum(v), len(terms)) for v in zip(*terms))
        r, s = F(p, 5), F(q, 7)
        check(averaged(r, s) == z == averaged(s, r), "two finite radial averages")
        centers += 1
    for r, b, d in product(range(11), range(-9, 10), range(1, 7)):
        atom_plus = F(b, d)
        atom_a = -r*atom_plus
        check(atom_a+r*atom_plus == 0, "marked atom sign")
        atoms += 1
    print("90: finite harmonic means", centers, "atom signs", atoms)


# Section 91. Polarization basis, arrows on negative lines and the two circle counts.
def positive_paths_tests_760():
    def pair(x, y):
        return x[0]*y[1]-x[1]*y[0]
    shears = plane = lines = ratios = 0
    for a, b, c, d in product(range(-3, 4), repeat=4):
        u, v = (a, b), (c, d)
        if pair(u, v) != 1:
            continue
        for k in range(-5, 6):
            t = F(k, 4)
            column = (t*a+c, t*b+d)
            check(pair(u, column) == 1 and pair(column, column) == 0, "polarization coordinates")
            check(pair(column, v) == t, "unipotent shear")
            shears += 1
    check(-1j*1j == 1 and (1j*1j) == (-1j*(-1j)), "descent after a minus sign")
    for c, u, j in product(range(-7, 8), range(-6, 7), range(1, 21)):
        rotation, marked = F(c, 3), F(u, 7)
        forward, reverse = rotation, -rotation
        check(forward+reverse == 0, "opposite displacements")
        right = -sum(rotation for _ in range(j+1))
        bottom = -sum(rotation for _ in range(j))
        check(marked+right+bottom == marked-(2*j+1)*rotation, "clockwise plane")
        plane += 1
        if j >= 2:
            check(marked+bottom == marked-j*rotation, "Dirichlet line")
            lines += 1
    primes = [2, 3, 5, 7]
    for d in product(range(-3, 4), repeat=4):
        m = [2, -3, 0, 5]
        x = [a+b for a, b in zip(m, d)]
        left = F(7, 3)*prod(F(p)**e for p, e in zip(primes, x))
        right = F(3, 2)*prod(F(p)**e for p, e in zip(primes, m))
        finite = [F(p)**(-e) for p, e in zip(primes, d)]
        check(left/right == F(14, 9)/prod(finite), "difference of exponents")
        check(all(y == 1 or max(y, 1/y) >= 2 for y in finite), "nonzero shift gap")
        ratios += 1
    print("91: shears", shears, "plane", plane, "line", lines, "volume ratios", ratios)


# Section 92. Positive Haar signs, determinant rescaling and cancellation of the common term.
def degree_tests_760():
    norms = common = examples = 0
    # exp(lambda) is inverse to the local norm.
    units = [F(1, 2), F(2, 3), F(3), F(5, 4), F(7, 5)]
    for u, a, b in product(units, repeat=3):
        original = (u, a, b)
        local = (F(9, 4), F(5, 3), F(4, 15))
        shifted = [v/t for v, t in zip(original, local)]
        check(prod(local) == 1 == prod(shifted)/prod(original), "rational basis product")
        check(all(1/w == t/v for v, w, t in zip(original, shifted, local)), "positive Haar")
        norms += 1
    for r, r0, n in product(range(8), range(5), range(1, 8)):
        for g, d, d0 in product((F(-2), F(-5, 4), F(3, 7), F(0)), range(-2, 3), range(3)):
            u = r*g+d
            u1, u0 = (r0+n)*g+d0, r0*g+d0
            check((u1-u0)/n == g and u-F(r, n)*(u1-u0) == d, "rank subtraction")
            common += 1
    for r, b, d, phi in product(range(8), units, units, units):
        # Model exp(gamma_S) and exp(Phi_+/2) by positive rationals.
        marked = d*b**r
        normalized = marked/phi**r
        check(normalized == d*(b/phi)**r, "restoring split factors")
        check(marked/b**r == d, "absolute normalization")
        examples += 1
    for p in (2, 3, 5, 7, 11):
        for j in range(1, 12):
            n = (p-1)*p**j
            check(n % p**j == 0 and n % p**(j+1) != 0 and n % (p-1) == 0, "weights")
    print("92: local norms", norms, "rank subtractions", common, "normalizations", examples,
          "weight valuations", 55)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    for file, expected in (
        ("original/0760/build/main.tex", "48befb921e0e809fb6eb6ee05bafb896bf20847ce1a5fceab903a799ed10f9b3"),
        ("translated/0760/main.tex", "9c2bb936f6520c8ccd1d3eaee65afd33f637622dcaeb5ab42d8eeffb86669241"),
    ):
        check(sha256((root/file).read_bytes()).hexdigest()==expected,file)
    introduction_760()
    period_scales_760()
    punctures_760()
    restrictions_760()
    curve_paths_760()
    lattice_jets_760()
    leg_cutoffs_760()
    path_interpolation_760()
    collisions_760()
    integral_columns_760()
    continuation_760()
    projectors_760()
    factor_760()
    incidence_760()
    bands_760()
    separation_packing_760()
    jet_quotients_760()
    horizontal_lifts_760()
    check_star_maps_760()
    star_sections_and_windows()
    time_multipliers_760()
    tate_lifts_760()
    depth_bounds_760()
    leaf_rows_760()
    box_units_760()
    augment_bands_760()
    sheared_windows_760()
    dyadic_walls_760()
    closing_lanes_760()
    high_slabs_760()
    residue_maps_760()
    compact_columns_760()
    measurable_relations_760()
    chamber_grids_760()
    local_transport_760()
    compact_depths_760()
    series_windows_760()
    integral_residue_760()
    frequency_annihilator_760()
    chart_distance_760()
    disk_parameters_760()
    connecting_760()
    delayed_matrices_760()
    short_star_models_760()
    fiber_homotopy_760()
    mobile_cuts_760()
    local_scalar_760()
    cube_motion_760()
    mobile_graphs_760()
    triangles_760()
    windows_760()
    ordered_marks_760()
    arch_budget_760()
    res_decay_760()
    entire_pair_760()
    clock_arrow_760()
    prefix_residue_760()
    connective_vol_760()
    grid_tests_760()
    hodge_lift_tests_760()
    period_graph_checks_760()
    corrected_periods_760()
    differential_actions_760()
    marked_torsion_tests_760()
    fricke_tests_760()
    disk_tests_760()
    relative_loop_tests_760()
    harmonic_germ_tests_760()
    positive_paths_tests_760()
    degree_tests_760()

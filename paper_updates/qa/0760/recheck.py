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


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    for file, expected in (
        ("original/0760/build/main.tex", "48befb921e0e809fb6eb6ee05bafb896bf20847ce1a5fceab903a799ed10f9b3"),
        ("translated/0760/main.tex", "6479b9d8de9c9253ee5b6bc4d4d8f55a892ed4308d4a6ac2da80b69b92be3321"),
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

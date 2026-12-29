"""Finite checks for the 25 December version. Only standard-library arithmetic."""
from fractions import Fraction as F
from math import isqrt

def check(ok, what):
    if not ok:
        raise ValueError(what)

def sqrt_bounds(q):
    """An enclosing rational interval, via integer square root."""
    den = 10**42
    num = isqrt(q.numerator * den**2 // q.denominator)
    lower, upper = F(num, den), F(num + 1, den)
    check(lower**2 <= q < upper**2, "square root")
    return lower, upper

def atan_recip(n):
    # Odd and even partial sums of arctan(1/n).
    value = sum(F((-1)**j, (2*j + 1) * n**(2*j + 1)) for j in range(36))
    return value, value + F(1, 73 * n**73)

def pi_bounds():
    # Machin's identity pi=16 arctan(1/5)-4 arctan(1/239).
    a, b = atan_recip(5)
    c, d = atan_recip(239)
    return 16*a - 4*d, 16*b - 4*c

def periods():
    def f(x):
        return x**3 + x**2 - 2*x + F(1,4)
    def root(s):
        x = F(s)
        y = x + F(1,10**8)
        check(f(x)*f(y) < 0, "cubic root sign")
        return x,y
    a,b,c = map(root, ("-2.04030221","0.13540924","0.90489296"))
    check(a[1] < b[0] and b[1] < c[0], "disjoint intervals")
    pi = pi_bounds()
    def distance(x, y):
        return sqrt_bounds(x[0]-y[1])[0], sqrt_bounds(x[1]-y[0])[1]
    def period(x, y):
        lo,hi = distance(c,a), distance(x,y)
        for _ in range(3):
            old = lo,hi
            lo = tuple((old[0][i] + old[1][i])/2 for i in (0,1))
            hi = tuple(sqrt_bounds(old[0][i]*old[1][i])[i] for i in (0,1))
        return pi[0]/lo[1], pi[1]/hi[0]
    u,v = period(c,b),period(b,a)
    def within(q,x,eps=F(1,10**7)):
        check(F(x)-eps < q[0] <= q[1] < F(x)+eps, x)
    within(u,"2.4902126")
    within(v,"1.9717377")
    for n,l,h in [(3,"5.66963","5.66964"),(35,"1.65989","1.65990")]:
        low,high = sqrt_bounds(F(n))
        p,q = 2*u[0]*v[0]/high,2*u[1]*v[1]/low
        check(F(l)<p<=q<F(h),f"period {n}")
        print(f"{l} < Ω({n}) < {h}")
    # The plotted lattice is rounded to five decimals.
    within(u,"2.49021",F(5,10**6))
    within(v,"1.97174",F(5,10**6))

def residue():
    def count(n):
        # a+bε in (Z/n)[ε]/ε².  For n=3 enumerate special fiber and tangent lifts.
        points = [(x,y) for x in range(n) for y in range(n)
                  if (y**2+y-x**3-x**2+2*x)%n == 0]
        lifts = [sum(((2*y+1)*t - (3*x*x+2*x-2)*s)%n == 0
                     for t in range(n) for s in range(n)) for x,y in points]
        # In the Y=1 chart the linearization at infinity is dZ=0.
        lifts.append(sum(t%n == 0 for t in range(n) for s in range(n)))
        return points,lifts
    points,lifts = count(3)
    check([sum(x==i for x,y in points) for i in range(3)] == [2,2,1],"affine counts")
    check(lifts == [3]*6, "tangent counts")
    a = 4 - len(lifts)
    t = F(1,3)
    check(a==-2 and 3**2*(1-a*t+3*t*t)==sum(lifts)==18,"Euler factor at 3")
    print("F₃ 上 6 个点。对偶数环上 18 个点。")


def surface():
    # y²=x³+a x²+b x, and the two partner cubics of §5.
    data = [(1,2),(-2,-7),(0,-1),(0,4)]
    def j(a,b):
        return F(256*(a*a-3*b)**3, b*b*(a*a-4*b))
    def size(a,b,p):
        return 1+sum((y*y-x**3-a*x*x-b*x)%p==0 for x in range(p) for y in range(p))
    for i in (0,2):
        a,b = data[i]
        check(data[i+1]==(-2*a,a*a-4*b),"partner coefficients")
    check(j(*data[0])==F(8000,7) and j(*data[1])==F(125000,49),"j-invariants")
    for (a,b),values in zip(data,[(6,16)]*2+[(8,12)]*2,strict=True):
        check(all(b*b*(a*a-4*b)%p for p in (5,11)),"nonsingular reductions")
        check(tuple(size(a,b,p) for p in (5,11))==values,"point counts")
    for (a,b),(x,y) in zip(data[1::2],[(-1,2),(2,4)],strict=True):
        check(y*y==x**3+a*x*x+b*x,"listed affine points")
    print("四条曲线在 5 和 11 处的点数、两个 j 不变量及两点的代入均相符。")


def quintic():
    from math import gcd
    # The genus-two curve in §7. Count in F_p, then F_p[w]/(w²-d).
    def counts(p):
        squares = {a*a%p for a in range(p)}
        d = next(a for a in range(2,p) if a not in squares)
        def mul(z,w):
            x,y=z
            u,v=w
            return (x*u+d*y*v)%p,(x*v+y*u)%p
        def evaluate(z):
            y=(1,0)
            for a in (1,-4,-3,3,5):
                u,v=mul(y,z)
                y=((u+a)%p,v)
            return y
        def points(field):
            from collections import Counter
            sq=Counter(mul(t,t) for t in field)
            return 1 + sum(sq[evaluate(z)] for z in field)
        return points([(a,0) for a in range(p)]),points([(a,b) for a in range(p) for b in range(p)])
    for p,r,s,h in ((23,25,587,583),(43,51,1917,2216)):
        a,b=counts(p)
        check((a,b)==(r,s) and a*a+b==2*(p+h),"quintic example")
        print(f"p={p}, N₁={a}, N₂={b}, #J={h}")
    check(gcd(23*583,43*2216)==1,"coprimality")
    coeff=[5,3,-3,-4,1,1]
    def poly(t,x):
        return sum(a*x**i for i,a in enumerate(t))
    def prod(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]+=x*y
        return c
    q,r=[12,20,1],[-3,-5,-19,1]
    check(all((x-y)%41==0 for x,y in zip(prod(q,r),coeff,strict=True)),"mod 41 product")
    check(all(poly(c,x)%41 for c in (q,r) for x in range(41)),"mod 41 factors")
    check(all(poly(coeff,x)%2 for x in range(2)),"mod 2 linear factors")
    # Reduction modulo the only irreducible monic quadratic over F2.
    t=[x%2 for x in coeff]
    while len(t)>2:
        v=t.pop()
        t[-1]^=v
        t[-2]^=v
    check(any(t),"mod 2 quadratic factor")
    for a,x,y,q in [(6,-3,3,F(105,4)),(36,-8,28,F(1360,49))]:
        check(y*y==x**3+a*a and F(3*x*x,2*y)**2-2*x==q,"doubling in §6")

def modular_symbols(even=False):
    """Sections 11 and 15. Recompute from the path relations, without a period input."""
    from math import gcd
    p = 389
    cols = range(1, 195)
    def add(row, tail, scale=1):
        for i, x in tail.items():
            y = row.get(i, 0) + x*scale
            if y:
                row[i] = y
            else:
                row.pop(i, None)
        return row
    def m(d, c):
        if c % p == 0 or d % p == 0:
            return {}
        t = d*pow(c, -1, p) % p
        return {min(t, p-t): F(1 if even or t <= 194 else -1)}
    def echelon(rows):
        pivots, det = {}, F(1)
        for row in rows:
            row = row.copy()
            while row:
                t = min(row)
                if t not in pivots:
                    a = row[t]
                    det *= a
                    pivots[t] = {i: x/a for i, x in row.items()}
                    break
                add(row, pivots[t], -row[t])
        return pivots, abs(det)
    def relations():
        for d, c in [(1,0)] + [(t,1) for t in range(p)]:
            yield add(m(d,c), m(-c,d))
            yield add(add(m(d,c), m(-d-c,d)), m(-c,d+c))
    pivots, _ = echelon(relations())
    free = [t for t in cols if t not in pivots]
    last = 192 if even else 193
    check(len(free) == 32 and last in free, "Manin rank and normalization column")
    def reduce_row(row):
        for t in sorted(pivots):
            if t in row:
                add(row, pivots[t], -row[t])
        return row
    def cusp(x):
        u, v = x.numerator, x.denominator
        a, b, c, d = 1, 0, 0, 1
        row = {}
        while v:
            h, r = divmod(u, v)
            u, v = v, r
            a, b, c, d = h*a+b, a, h*c+d, c
            det = a*d-b*c
            check(abs(det) == 1, "unimodular step")
            add(row, m(d*det, c))
        check(F(a,c) == x, "continued fraction")
        return row
    def hecke(t):
        x = F(1,t)
        row = add({}, cusp(x), 2)
        for y in (2*x, x/2, (x+1)/2):
            add(row, cusp(y))
        return row
    check(1+sum((y*y+y-x**3-x*x+2*x)%2==0 for x in range(2)
                for y in range(2)) == 5, "mod 2 point count")
    other = [t for t in free if t!=last]
    hecke_piv, absdet = echelon(reduce_row(hecke(t)) for t in other)
    check(sorted(hecke_piv)==other and absdet==(28600 if even else 11600), "Hecke determinant")
    values = {last: F(2)}
    def evaluate(row):
        return sum(a*values[i] for i,a in row.items())
    for basis in (hecke_piv, pivots):
        for t in sorted(basis, reverse=True):
            values[t] = -evaluate({i:a for i,a in basis[t].items() if i!=t})
    check(sorted(values) == list(cols) and all(x.denominator==1 for x in values.values()),
          "all 194 symbols integral")
    check(all(evaluate(row)==0 for row in relations()), "all Manin relations")
    check(all(evaluate(hecke(t))==0 for t in cols), "all Hecke relations")
    check(all(evaluate(cusp(F(1,t)))==(-1 if even else 1)*values[t] for t in cols), "path orientation")
    if even:
        check(values[9]==1, "even normalization")
        test = sum(evaluate(cusp(F(a,5))) * (1 if a in (1,4) else -1) for a in range(1,5))
        check(test==8, "quadratic sign")
        sums = [F(0)]*5
        for i in range(30):
            a = pow(3,i,31)
            if a<=15:
                sums[-i%5] += evaluate(cusp(F(a,31)))
        check(sums == [1,0,1,-1,-1], "even sums")
        from math import comb
        check([sum(s*(-1)**k*comb(i,k) for i,s in enumerate(sums)) for k in range(3)]
              ==[0,5,-8], "first three coefficients")
        print("Even Manin, Hecke:",len(pivots),len(hecke_piv),absdet,list(map(int,sums)))
        return values
    v8 = [evaluate(cusp(F(a,8))) for a in range(1,8,2)]
    check(v8 == [1,1,-1,-1] and sum(x*y for x,y in zip(v8,[1,1,-1,-1]))==4,
          "mod 8 cusps")
    psi_bar = {2**r%11: -r%5 for r in range(10)}
    sums = [0]*5
    for a in range(44):
        if gcd(a,44)==1:
            sums[psi_bar[a%11]] += (-1)**(a//2)*evaluate(cusp(F(a,44)))
    check(sums == [-4,0,4,-8,8], "mod 44 cusp sums")
    print("Manin, Hecke, cusps:", len(pivots), len(hecke_piv), absdet,
          list(map(int,v8)), list(map(int,sums)))
    return values


def trace_values():
    """Section 11. Cyclotomic arithmetic, small reductions and trace Gram matrix."""
    from math import gcd
    from itertools import permutations

    def det(m):
        total = 0
        for p in permutations(range(len(m))):
            term = 1
            for i, col in enumerate(p):
                term *= m[i][col] * (-1)**sum(prev>col for prev in p[:i])
            total += term
        return total
    def mult(a,b):
        n = len(a)
        return [sum(x*b[(j-i)%n] for i,x in enumerate(a)) for j in range(n)]
    def mod_cyc(a):
        return [t-a[-1] for t in a[:-1]]
    w = [-1,0,1,-2,2]
    z2 = [0,0,1,0,0]
    u = [0,1,0,0,1]
    theta = [-2*t for t in mult(z2,w)]
    check(mod_cyc(theta) == mod_cyc(mult([2,-2,0,0,0],mult(u,u))), "theta")
    check(mod_cyc(mult(u,u))==mod_cyc([1,-1,0,0,-1]),"real cyclotomic unit")
    alpha = [3,4,0,-4,-3]
    check(mult(theta,alpha)==[8,-2,-2,-2,-2],"trace vector")
    check(mod_cyc(mult(mult(z2,w),alpha))==[-5,0,0,0], "Fourier identity")
    check(sum(alpha)==0, "trace zero")
    for factor, residue in [(8,3),(4,5)]:
        check(pow(2,factor,11)==residue, "stated residue")
    vals = [[j*b%10 for j in range(1,5)] for b in (8,4)]
    check(all(sum(row)==20 for row in vals), "leading valuations")
    matrix = [[a-d,b-c] for a,b,c,d in vals]
    check(matrix==[[6,2],[-2,6]] and det(matrix)==40, "valuation matrix")
    check((F(25,11)**2-5)==F(20,121),"norm c")
    check(F(20,121)*4==F(80,121) and F(80,121)/F(5,121)==16,"field factors")
    for p,count in ((11,8),(23,20),(67,63)):
        n = 1+sum((y*y-x**3+4*x*x+32*x+16)%p==0 for x in range(p) for y in range(p))
        check(n==count, "good reduction at "+str(p))
    check(gcd(20*23,63*67)==1,"torsion bound")
    check(33**2==13**3-4*13**2-32*13-16,"P")
    def twice(x,y):
        slope = (3*x*x-8*x-32)*pow(2*y,-1,23)%23
        z = (slope*slope+4-2*x)%23
        return z,(slope*(x-z)-y)%23
    check(twice(*twice(13,33))==(12,19), "P at 23")
    def trace(x):
        # Trace from the real cyclotomic field for symmetric expressions.
        return F(11*x[0]-sum(x),2)
    orbit = [[int((j%11) in (2**i%11,(-2**i)%11)) for j in range(11)] for i in range(5)]
    check(all(trace(x)==-1 for x in orbit),"trace of beta")
    gram = [[trace(mult(x,y)) for y in orbit] for x in orbit]
    check(gram==[[9 if i==j else -2 for j in range(5)] for i in range(5)]
          and det(gram)==11**4,"trace Gram matrix")
    check(det([[1+(i==j) for j in range(4)] for i in range(4)])==5,"polarization index")
    b = orbit[0]
    unit = [1]+[0]*10
    def add(x,y,k=1):
        return [a+k*c for a,c in zip(x,y,strict=True)]
    x = [-a for a in mult(b,add(b,unit,2))]
    two_y_root = mult([0,1]+[0]*8+[-1],mult(mult(add(b,unit),add(b,unit)),
                                                   add(add(mult(b,b),b),unit,-1)))
    four_f = add(unit,add(mult(mult(x,x),add(x,unit)),x,-2),4)
    check(mod_cyc(mult(two_y_root,two_y_root))==mod_cyc(four_f),"cyclotomic point")
    # Section 12, the reduced tangent and the normalized leading term.
    fx, fy = -(3*13**2-8*13-32), 2*33
    check((fx,fy)==(-371,66) and gcd(fx,fy)==1, "integral smoothness")
    check(fy%11==0 and fx%11!=0 and pow(-fx,2,11)==9==(-2)%11,"contact")
    print("Contact at 11:", pow(-fx,2,11))
    print("Trace computations: 40, 8/20/63, det=11^4, index=5, theta, alpha, S.")


def density():
    """Section 13. Compare the finite averages, with exact rational arithmetic."""
    from math import prod
    trials = 0
    for ell in (3,5,7,11):
        l = F(ell)
        def beta(r):
            return prod(1-l**(1-2*i) for i in range(1,(r+1)//2+1))
        def b(m):
            return prod(l**(2*a)-1 for a in range(1,m+1))
        def w(j,i):
            return (-1)**i*l**(j*(2-j)+i*(1-2*j))/(b(j)*b(i))
        for g in range(1,6):
            p = []
            for j in range(g+1):
                weight = sum(w(j,i) for i in range(g-j+1))
                if j:
                    p.append(weight*(1-l**(-2*j)))
                p.append(weight*l**(-2*j))
            check(sum(p)==1 and min(p)>=0, "fixed dimensions")
            check(sum(w(j,g-j) for j in range(g+1))==0, "weight cancellation")
            if g==1:
                check(p[2]==1/(l*(l**2-1)) and p[1]==1/l, "SL_2")
            for r in range(11):
                h = (r+1)//2
                if r>=2:
                    check(beta(r)==(1-1/l)*beta(r-1)+(1-l**(1-r))*beta(r-2)/l,
                          "Schur recurrence")
                expected = sum(weight*beta(r-d)*prod(1-l**(j-r) for j in range(d))
                               for d,weight in enumerate(p) if d<=r)
                closed = beta(r)*sum((-1)**a*l**((1-2*h)*a)/b(a) for a in range(g+1))
                check(expected==closed, f"density ell={ell}, g={g}, r={r}")
                if g==1:
                    check(closed==beta(r)*(1-l**(2-2*h)/(l*(l**2-1))), "elliptic")
                trials += 1
    print("Density samples:", trials)


def prime_table():
    """Sections 13, 15. Fixed F_1 and the two finite tests through 30,000."""
    from itertools import product
    from math import isqrt
    def prime(n):
        return all(n % d for d in range(2,isqrt(n)+1))
    sl2 = [(a,b,c,d) for a,b,c,d in product(range(5), repeat=4)
           if (a*d-b*c)%5==1]
    check(len(sl2)==120 and (len(sl2)-1)*F(4,5)/len(sl2)==F(119,150), "density")
    symbols = modular_symbols()
    p = 389
    row = [0]+[int(symbols[t]) if t<=194 else -int(symbols[p-t]) for t in range(1,p)]
    table = [[0]*p]+[[row[(d*pow(c,-1,p))%p] for d in range(p)] for c in range(1,p)]

    def path(u,v):
        # Oddness supplies the sign of the oriented pair of convergents.
        c,d,sign,total = 0,1,-1,0
        while v:
            h,r = divmod(u,v)
            u,v = v,r
            c,d = (h*c+d)%389,c
            total += sign*table[c][d]
            sign = -sign
        return total
    check(path(1,4)==0 and path(-1,4)==0, "level 4 cusps")
    check([path(a,8) for a in range(1,8,2)]==[1,1,-1,-1],"path signs")
    def field_value(q, degree=5):
        factors = [r for r in range(2,q) if (q-1)%r==0 and prime(r)]
        root = next(x for x in range(2,q) if all(pow(x,(q-1)//r,q)!=1 for r in factors))
        # Evaluate the whole character sums, not just their first residues.
        sums = [0]*degree
        b = 1
        for j in range(q-1):
            sums[(-j)%degree] += path(q+4*b,4*q)
            b = b*root%q
        check(b==1 and sum(sums)==0, "constant term at "+str(q))
        return sums
    def determinant(rows):
        if not rows:
            return 1
        return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in rows[1:]])
                   for j,x in enumerate(rows[0]))
    def norm(c):
        return determinant([[c[(i-j)%5]-c[(4-j)%5] for j in range(4)] for i in range(4)])
    for coefs, expected in [([4,-4,2,0,-2],80), ([16,2,-2,-16,0],2**4*5**3*11**2),
                             ([0,5,0,-5,0],5**5),([1,0,1,-1,-1],25)]:
        check(norm(coefs)==expected, "norm of theta")
    def two_parts(matrix):
        # Determinantal divisors from all minors. Only 4 columns.
        from itertools import combinations
        from math import gcd
        ds = [1]
        for r in range(1,5):
            a = gcd(*(determinant([[matrix[i][j] for j in col] for i in ix])
                      for ix in combinations(range(len(matrix)),r)
                      for col in combinations(range(4),r)))
            if not a:
                break
            ds.append(a)
        factors = [a//b for a,b in zip(ds[1:],ds)]
        return 5-len(ds),[d&-d for d in factors if d%2==0]
    quartics = {41:(9,2,[],[2]),73:(1,2,[],[2]),97:(0,4,[],[]),113:(6,2,[2,2],[2,4])}
    eligible = [q for q in range(9,114,8) if prime(q)
                and not any((x**3-4*x*x-32*x-16)%q==0 for x in range(q))]
    check(eligible==list(quartics), "eligible quartic primes")
    for q,(a,r,d1,d2) in quartics.items():
        v = field_value(q,4)
        check(v==[a,0,-a,0], str((q,v)))
        rows = [v[k:]+v[:k] for k in range(4)]
        check(two_parts(rows)==(r,d1), "first presentation")
        check(two_parts(rows+[[1]*4])==(r-1,d2), "norm relation")
        print(q,v,(r,d1,d2))
    def local(q):
        square_counts = [0]*q
        for y in range(q):
            square_counts[y*y%q] += 1
        rhs = [(((x-4)*x-32)*x-16)%q for x in range(q)]
        N = 1+sum(square_counts[v] for v in rhs)
        def divisions(x):
            # Psi_4/Psi_2 and Psi_5 for y^2=x^3-4x^2-32x-16.
            b2,b4,b6,b8 = -16,-64,-64,-768
            d3 = (3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8)%q
            t = (2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+10*b8*x*x+
                 (b2*b8-b4*b6)*x+b4*b8-b6*b6)%q
            return t,(16*rhs[x]**2*t-d3**3)%q
        def plus(a,b):
            if a is None:
                return b
            if b is None:
                return a
            x,y = a
            z,w = b
            if x == z and (w+y)%q==0:
                return None
            slope = ((w-y)*pow(z-x,-1,q) if x!=z else
                     (3*x*x-8*x-32)*pow(2*y,-1,q))%q
            u = (slope*slope+4-x-z)%q
            v = (slope*(x-u)-y)%q
            check(v*v%q==rhs[u], "addition check")
            return u,v
        def multiple(n):
            point = (13%q,33%q)
            total = None
            while n:
                if n%2:
                    total = plus(total,point)
                n //= 2
                point = plus(point,point)
            return total
        if N%5:
            x,y = multiple(pow(5,-1,N))
            t,five = divisions(x)
            a = 9 if q==11 else -pow(2*y*t,5,q)*pow(five,-3,q)%q
            check(a!=0 and pow(a*pow(five,-2,q),(q-1)//5,q)==1, "contact class")
            return 0,pow(five,(q-1)//5,q)!=1,a
        if N%25:
            return 1,multiple(N//5) is not None,None
        tors = 1+sum(square_counts[v] for x,v in enumerate(rhs)
                     if square_counts[v] and divisions(x)[1]==0)
        check(tors in (5,25), "rational 5-torsion")
        return (1,multiple(N//5) is not None,None) if tors==5 else (2,False,None)
    special = {11:(9,4,[4,-4,2,0,-2]),241:(11,1,[16,2,-2,-16,0]),
               211:(34,1,[0,5,0,-5,0]),191:(11,1,[0]*5)}
    counts = {limit:[[0,0] for _ in range(3)] for limit in [2000,30000]}
    seen = set()
    for q in range(11,30001,10):
        if not prime(q):
            continue
        values = field_value(q)
        residue = -sum(i*x for i,x in enumerate(values))%5
        d,passed,a = local(q)
        if q in special:
            target,test,sums = special[q]
            check((d,a,pow(a,(q-1)//5,q),values)==(0,target,test,sums), str((q,d,a,values)))
            check(q!=11 or residue==3, "leading residue at eleven")
            seen.add(q)
            print(q,d,a,values,flush=True)
        check(bool(residue)==passed, "comparison at "+str(q))
        for limit, rows in counts.items():
            if q<=limit:
                rows[d][1] += 1
                rows[d][0] += int(passed)
    check(seen==set(special), "four conductors")
    print(counts)
    check(counts=={2000:[[47,63],[6,9],[0,1]],30000:[[511,675],[99,127],[0,6]]}, "frequency table")
    check([sum(c) for c in zip(*counts[30000])]==[610,808],"totals")


def chart_curve(src):
    """Figure 5. Count square roots in F_p for both curves. No isogeny assumed."""
    import re
    from math import fsum, log
    from bisect import bisect_right
    from pathlib import Path
    src = Path(src).read_text(encoding='utf-8')
    check(r't^6+4t^4+4t^2+1' in src and r'u^3+4u^2+4u+1' in src, 'curve equations')
    series = []
    for name in ('curvepath', 'jacobianpath'):
        data = src.split('\\def\\' + name + '{', 1)[1].split('}', 1)[0]
        pairs = re.findall(r'\((\d+),(-?[0-9]+\.[0-9]{4})\)', data)
        check([int(x) for x, y in pairs] == list(range(121)), name)
        series.append([y for x, y in pairs])
    # Only primes above sqrt(10^3) occur. Compare integer 60th powers.
    sieve = bytearray(100001)
    powers, logs_y, logs_j = [], [], []
    for p in range(2, 100001):
        if sieve[p]:
            continue
        if p*p <= 100000:
            for k in range(p*p, 100001, p):
                sieve[k] = 1
        if p*p <= 1000:
            continue
        roots = bytearray(p)
        roots[0] = 1
        for u in range(1, (p+1)//2):
            roots[u*u % p] = 2
        # u=t^2 on Y. Both square-root counts are evaluated independently.
        ny, ne = 2, 1
        for u, mult in enumerate(roots):
            both = roots[(u*(u+2)*(u+2)+1) % p]
            ny += mult * both
            ne += both
        check(ny == 2*ne - (p+1), ('point counts', p))
        powers.append(p**60)
        logs_y.append(log(ny/p))
        logs_j.append(2*log(ne/p))
    max_residual = 0.0
    for i in range(121):
        lo = bisect_right(powers, isqrt(10**(180+i)))
        hi = bisect_right(powers, 10**(180+i))
        for key, logs in enumerate((logs_y, logs_j)):
            observed = fsum(logs[lo:hi])
            expected = series[key][i]
            check(format(observed, '.4f') == expected, (i, key, expected, observed))
            max_residual = max(max_residual, abs(observed-float(expected)))
    print('Figure 5:', len(powers), 'primes, 242 ordinates, max |error|', max_residual)


def markings():
    """Section 23. Work modulo 13 on the unramified side of the marking."""
    p = 13
    i = 3 * pow(2, -1, p) % p
    check((i, (i*i+1) % p, (3-2*i) % p) == (8,0,0), 'place at 13')
    r = [(2+i)%p,(2-i)%p,(3+2*i)%p]
    square = {a*a%p for a in range(1,p)}
    check(r == [10,7,6] and [a in square for a in r]==[True,False,False], 'residue classes')
    def count(d):
        return 1+sum((d*y*y - x**3 + x - 1) % p == 0 for x in range(p) for y in range(p))
    points = [count(d) for d in [1, r[0]*r[2], r[1]*r[2]]]
    traces = [p+1-n for n in points]
    check(points == [19,9,19] and traces == [-5,5,-5], 'quadratic markings')
    print('p=13, residues',r, 'points',points,'traces',traces)

    iv = (-3 * pow(2, -1, p)) % p
    check(((iv*iv+1)%p, (3+2*iv)%p, (2+iv)%p, (2+i)%p)==(0,0,7,10), 'marked conjugate')
    check(not any((x**3-x**2+6)%p==0 for x in range(p)), 'irreducible at the conjugate place')
    tw = [p+1-count(a) for a in [2+iv,2+i]]
    check(tw==[5,-5] and [2*t for t in tw]==[10,-10], 'degree-one contributions')
    print('marked cubic at 13: no root at the conjugate place, traces',tw,'twice the traces',[2*t for t in tw])


def incomplete_data(src):
    """Section 26. Finite checks only, not a test of limiting laws or existence."""
    from itertools import product
    from pathlib import Path
    import re
    tex = Path(src).read_text(encoding="utf-8")
    # Count a real comparison with weight 1/2, a random-coordinate comparison
    # with weight 1. Each wrong bit can change the corresponding score at most
    # by this weight times (8 h) (2 h).  The rates below are in units of h^-2.
    observed = re.findall(r'&1/\((\d*)\\pi h\^2\)&1/\((\d+)h\^2\)',tex)
    check(observed == [('2','32'),('','16')], 'comparison table')
    for row, factor in zip(observed, [F(1),F(1,2)]):
        dis = F(4,1)/(4*factor)   # coefficient of 1/pi
        check(dis/2 == F(1,int(row[0] or 1)), 'disagreement bound / 2')
        check(F(1,2)/(8*2*factor)==F(1,int(row[1])), 'threshold for rounding')
    for h in (1,2,12):
        for j,k in product(range(-h,h+1),repeat=2):
            # Integral of 8h|u-k| on the disagreement interval by trapezoid rule
            # (the integrand is affine there); divide by the interval length 2h.
            value = F(8*h*abs(j-k)*abs(j-k),2*2*h)
            check(value==2*(j-k)**2, 'single clean coordinate')
    # The nontrivial q-adic obstruction in the quaternion example, modulo 8.
    primitive = [v for v in product(range(8),repeat=4) if any(x%2 for x in v)]
    check(len(primitive)==3840 and all(sum(x*x for x in v)%8 for v in primitive),
          'no primitive four-square zero modulo eight')
    # Multiplication in Q[sqrt(2),sqrt(17)], coefficient order 1,x,y,xy.
    def mul(a,b):
        c=[F(0)]*4
        for i,j in product(range(4), repeat=2):
            c[i^j] += a[i]*b[j]*(2 if i&j&1 else 1)*(17 if i&j&2 else 1)
        return tuple(c)
    def act(x,mask):
        return tuple(-v if i&mask else v for i,v in enumerate(x))
    def scalar(x):
        return (x,0,0,0)
    def neg(x):
        return tuple(-v for v in x)
    u,v = (6,1,0,0),(17,0,4,0)
    alpha = mul(u,v)
    check(mul(u,act(u,1))==scalar(34) and mul(v,act(v,2))==scalar(17), 'positive norms')
    check(u[0]>0 and v[0]>0 and 6**2>2 and 17**2>16*17,'total positivity')
    a=mul((0,0,0,F(1,34)),act(u,1))
    b=mul((0,0,F(1,17),0),act(v,2))
    check(mul(a,u)==(0,0,0,1) and mul(b,v)==(0,0,1,0),'lift ratios')
    for mask,t in [(1,a),(2,b)]:
        check(mul(alpha,mul(t,t))==act(alpha,mask),'action on alpha')
        check(mul(act(t,mask),t)==scalar(-1),'square of the lift')
    check(act(b,1)==b and act(a,2)==neg(a) and mul(act(b,1),a)==neg(mul(act(a,2),b)),
          'anticommuting lifts')
    check(17%8==1 and 6**2%17==2 and (-5*pow(3,-1,8))%8==1, '2-adic and 17-adic square tests')
    # The two distances and polarization only assume the stated diagonal Gram matrix.
    def dot(x,y):
        return sum(4*a*b for a,b in zip(x,y))
    x,y,s = (F(1,2),F(1,2)), (F(-1,2),F(1,2)), (1,0)
    check((dot(x,x),dot(y,y),dot(s,s),dot(x,s))==(2,2,4,2),'two distances')
    check(dot(x,x)+dot(s,s)-dot(y,y)==2*dot(x,s) and dot(x,s)%dot(s,s)!=0,
          'polarization and nonintegrality')
    print('comparison bounds, 3840 primitive residues, quaternion lift identities, distances 2,2')


def point_lattice():
    """Section 27. Character tables of elementary abelian groups up to order 64."""
    from math import comb,prod
    from itertools import product
    from collections import Counter
    for m in range(7):
        n=2**m
        char=[[(-1)**((i&j).bit_count()) for j in range(n)] for i in range(n)]
        check(all(sum(a*b for a,b in zip(row,other))==n*(i==j)
                  for i,row in enumerate(char) for j,other in enumerate(char)),
              'character orthogonality')
        table=[row[:] for row in char]
        for k in range(m):
            # On each pair use [[1,0],[1,-1]] on rows, paired with C2 <- C2 - C1.
            # Both operations are unimodular, and [[1,1],[1,-1]] becomes diag(1,2).
            for i in range(n):
                if i & 2**k:
                    table[i]=[a-b for a,b in zip(table[i-2**k],table[i])]
            for row in table:
                for j in range(n):
                    if j & 2**k:
                        row[j]=row[j]-row[j-2**k]
        diag=[table[i][i] for i in range(n)]
        check(all(x==0 for i,row in enumerate(table) for j,x in enumerate(row) if i!=j),
              'diagonal after unimodular changes of basis')
        check(Counter(diag)=={2**j:comb(m,j) for j in range(m+1)},'Smith multiplicities')
        check(prod(diag)**2==n**n,'square index')
        if n<=8:
            for u in product(range(1,n,4) if n>1 else [1],repeat=n):
                inside=all(sum(a*b for a,b in zip(u,r))%n==0 for r in char)
                check(inside==(n<=4 or prod(u)%8==1), 'signed normal generator criterion')
    print('point lattices n=1,2,4,8,16,32,64: Smith forms and square indices; membership through n=8')


# §28. Polynomial coefficients are in increasing degree, with () for zero.
def cut(a):
    i=len(a)
    while i and a[i-1]==0:
        i-=1
    return tuple(a[:i])

def add(a,b):
    from itertools import zip_longest
    return cut([x+y for x,y in zip_longest(a,b,fillvalue=0)])

def scale(a,x):
    return cut([v*x for v in a])

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return cut(c)

def mod(a,p):
    return cut([x%p for x in a])

def divide(a,b,p=None):
    # Exact long division over Q, over a prime field, or by a monic modulus.
    if not b:
        raise ZeroDivisionError
    a=list(a)
    q=[0]*(len(a)-len(b)+1)
    inv=(pow(b[-1],-1,p) if p else F(1,b[-1])) if b[-1]!=1 else 1
    for i in reversed(range(len(q))):
        q[i]=a.pop()*inv
        if p:
            q[i]%=p
        for j,x in enumerate(b[:-1]):
            a[i+j]-=q[i]*x
    return cut(q),mod(a,p) if p else cut(a)

def quotient(a,b):
    q,r=divide(a,b)
    check(not r,'exact polynomial division')
    return q

def polygcd(a,b,p=None):
    while b:
        a,b=b,divide(a,b,p)[1]
    return a

def evalpoly(a,x):
    y=0
    for c in reversed(a):
        y=y*x+c
    return y

def primitive(v):
    from math import lcm,gcd
    k=lcm(*(x.denominator for x in v))
    v=[int(x*k) for x in v]
    t=gcd(*v)
    return tuple(x//t for x in v)

def det_int(rows):
    # Bareiss elimination with exact division.
    rows=[row[:] for row in rows]
    d=sgn=1
    for i in range(len(rows)-1):
        if rows[i][i]==0:
            k=next(j for j in range(i+1,len(rows)) if rows[j][i])
            rows[i],rows[k]=rows[k],rows[i]
            sgn=-sgn
        for r in rows[i+1:]:
            for j in range(i+1,len(rows)):
                r[j],err=divmod(r[j]*rows[i][i]-r[i]*rows[i][j],d)
                check(not err,'integer determinant')
        d=rows[i][i]
    return rows[-1][-1]*sgn

curve28=(1,1,1,1,0,1)

def finite_layers(table=None):
    """Arithmetic for the descent coordinates, point counts and the trace point."""
    from math import factorial
    from itertools import product
    from collections import Counter
    f=curve28
    fp=tuple(k*v for k,v in enumerate(f) if k)
    check(fp==(1,2,3,0,5) and evalpoly(f,0)==1 and evalpoly(f,-1)==-1,
          'derivative and unit norms')
    mat=[]
    for polynomial,number in [(f,4),(fp,5)]:
        for i in range(number):
            mat.append([0]*i+list(reversed(polynomial))+[0]*(number-1-i))
    r=2297
    check(det_int(mat)==r and all(r%i for i in range(2,isqrt(r)+1)), 'prime discriminant')
    check(mod(mul(mul((469,1),mul((740,1),(740,1))),(321,348,1)),r)==f,'factorization')
    check(pow((348**2-4*321)%r,(r-1)//2,r)==r-1,'irreducible quadratic')
    check(pow(4/pi_bounds()[0],2)*F(factorial(5),5**5)*sqrt_bounds(F(r))[1]<3,'Minkowski')
    def power(u,n,p):
        result=(1,)
        while n:
            if n%2:
                result=divide(mul(result,u),f,p)[1]
            u=divide(mul(u,u),f,p)[1]
            n//=2
        return result
    def degree(p):
        return len(polygcd(mod(f,p),mod(add(power((0,1),p*p,p),(0,-1)),p),p))-1
    test=[p for p in range(1,98,8) if p>1 and all(p%i for i in range(2,isqrt(p)+1))]
    check(test==[17,41,73,89,97] and degree(2)==0,'candidate primes')
    degrees=[degree(p) for p in test]
    check(degrees==[5,0,2,5,0],'gcd degrees')
    check(all(pow(r,(p-1)//2,p)==pow(p,(r-1)//2,r)==1 for p in [41,97]),'splitting')
    def unit_bits(u):
        v=add(power(u,31,4),(-1,))
        check(all(not x%2 for x in v),'unit power')
        return sum(((x//2)%2)<<i for i,x in enumerate(v))
    values=[unit_bits(u) for u in [(0,-1),(1,1),(-3,-1)]]
    check(values==[0b00110,0b01111,0b10100] and evalpoly(f,-3)==-263 and -263%8==1,
          'unit classes')
    check(len({i^j^k for i in [0,values[0]] for j in [0,values[1]]
               for k in [0,values[2]]})==8, 'independence')
    print('disc, gcd degrees, b masks',r,degrees,values)
    def counts(p,d):
        check(pow(d,(p-1)//2,p)==p-1, 'extension field')
        def prod(z,w):
            x,y=z
            a,c=w
            return (x*a+d*y*c)%p,(x*c+y*a)%p
        def f_ext(z):
            u,v=0,0
            for a in reversed(f):
                u,v=prod((u,v),z)
                u=(u+a)%p
            return u,v
        elems=list(product(range(p),repeat=2))
        squares=Counter(prod(z,z) for z in elems)
        n1=1+sum((y*y-evalpoly(f,x))%p==0 for x in range(p) for y in range(p))
        n2=1+sum(squares[f_ext(z)] for z in elems)
        h=lambda z:(z*z+n2)//2-p
        check((n1*n1+n2)%2==0,'parity')
        return n1,n2,h(n1)*h(2*p+2-n1)
    orders=[counts(p,d) for p,d in [(3,2),(5,2),(7,3)]]
    check(orders==[(3,13,128),(6,38,1024),(3,59,2889)],'reduction counts')
    print('two field counts and Jacobian order over the square field',orders)
    a,b,_=counts(41,3)
    check((a,b,(a*a+b)//2-41)==(55,1707,2325),'local multiplier in Section 29')
    print('at 41',a,b,(a*a+b)//2-41)
    auxiliary_numbers(counts,table)
    # Clear denominators first for the intersection identity.
    h0=(-92,-37,249)
    a=(51,-652,25)
    b0=(-15,-118,29)
    ab=add(mul(a,a),scale(mul(b0,b0),-41))
    check(scale(add(scale(f,92**2),scale(mul(h0,h0),-1)),4)==mul((0,-1),ab),
          'trace parabola')
    check(77**2%256==41,'dyadic root')
    part=add(a,scale(b0,77))
    check(all(x%2==0 for x in part),'divisibility by two')
    lift=mod([x//2 for x in part],4)
    unit=mod(scale(lift,pow(lift[-1],-1,4)),4)
    check(unit==(0,3,1) and unit_bits(unit)==0b10010,'local Kummer class')
    # For a^2+a+1=0 and a^3=1, reduce (a^2)^2-f(a).
    check(divide(add((0,0,0,0,1),scale(f,-1)),(1,1,1))[1]==(0,2),'regularity calculation')
    check(not divide(mod(fp,2),(1,1,1),2)[1] and
          mod(fp,2)==mod(mul((1,1,1),(1,1,1)),2),'singular locus')
    print('trace parabola and local lift mod 4',unit,'b mask',unit_bits(unit))
    return a,b0,ab,scale(h0,F(1,92))


def auxiliary_numbers(counts,table=None):
    """Section 29, auxiliary primes. When provided, check the full set of
    good-prime triples from line 42204 in the reference database as well."""
    from math import comb
    def pair(p):
        d=next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1)
        n1,n2,_=counts(p,d)
        a=p+1-n1
        b,err=divmod(n2-p*p-1+a*a,2)
        check(not err,'Euler integer')
        return n1,n2,a,b
    if table is not None:
        for p,c,d in table:
            check(pair(p)[2:]==(-c,d),'third-party Euler coefficients '+str(p))
        print('matched',len(table),'database Euler triples')
    small={v:pair(v) for v in [3,11,37]}
    check(small=={3:(3,13,1,2),11:(17,127,-5,15),37:(47,1441,-9,76)},'auxiliary counts')
    print('v:(N1,N2,a,b)',small)
    def polynomial(v):
        _,_,a,b=small[v]
        return v*v,-a*v,b,-a,1
    for v,roots in [(11,[7,10]),(37,[11,17])]:
        _,_,a,b=small[v]
        check(b%v and [x for x in range(v) if (x*x-a*x+b)%v==0]==roots,'ordinary pairs')
        t=(0,1)
        for _ in range(v*v-1):
            t=divide((0,)+t,polynomial(3),v)[1]
        check(len(polygcd(polynomial(3),mod(add(t,(0,-1)),v),v))==1,'irreducibility')
    check([x for x in range(37) if evalpoly(polynomial(11),x)%37==0]==[6,8,21,34],
          'quartic roots')
    check(6*8%37==21*34%37==11 and all((t*t-53)%p==0 for p,t in [(11,3),(37,4),(149,65)]),
          'splitting and products')
    check(149%37==1 and pow(5,18,37)==36,'at 149')
    def projective_order(t):
        a,b,c,d=t
        x,y,z,w=1,0,0,1
        for j in range(1,38):
            x,y,z,w=(x*a+y*c)%37,(x*b+y*d)%37,(z*a+w*c)%37,(z*b+w*d)%37
            if not (y or z) and x==w:
                return j
    check(projective_order((1,1,0,1))==37 and projective_order((0,-1,1,3))==19,
          'two projective orders')
    check(comb(18,9)%37!=0,'ordinary CM example')
    check(11*27%37==17*24%37==1 and [pow(x,6,37) for x in (11,27,17,24)]==[1,1,27,11],
          'sixth power')
    order=next(j for j in range(1,7) if j%2==0 and pow(11,j,37)==pow(27,j,37)==1)
    check((27*pow(11,-1,37)-1)%37!=0 and order==6,
          'commutator and order after interchange')
    check((11**2%37,17**2%37,11*17%37)==(10,30,2),'residual products')
    print('at 11 and 37: ordinary pairs, splitting, projective orders, sixth power checked')


def kummer_coords(u,g,twist=1):
    # y equals g(x)*sqrt(twist) at the two abscissae of u.
    u=scale(u,F(1,u[-1]))
    check(len(u)==3 and u[-1]==1,'affine pair')
    t,s=u[0],-u[1]
    check(t and s*s!=4*t,'distinct nonzero abscissae')
    r=divide(g,u)[1]+(0,0)
    a,b=r[:2]
    product=twist*(a*a+s*a*b+t*b*b)
    w=(2+s+2*t+s*t+s*t*t-2*product)/(s*s-4*t)
    return primitive((1,s,t,w))

def kummer_inputs(data):
    f=curve28
    a,b,ab,h=data
    c=scale((-4467402,-6647279,-3645237,2396968),F(1,27704766))
    check(len(polygcd(a,b))==1 and not divide(add(mul(a,c),mul(b,h)),ab)[1],
          'residual cubic')
    u=quotient(add(scale(mul(c,c),41),scale(f,-1)),ab)
    k_u=kummer_coords(u,c,41)
    check(k_u==(27831247556,-28536716967,30622491968,12930073892),
          'anti-invariant point')
    check(all(not x%41 for x in k_u[:3]) and k_u[3]%41,'reduction at 41')
    print('k(U)',k_u,flush=True)
    # Interpolate exactly. At the next pair g_new = -g + 2*u_new/u_new(0).
    u=(0,0,1)
    g=(1,F(1,2),F(3,8))
    points={}
    for j in range(3,101):
        u=quotient(add(f,scale(mul(g,g),-1)),(0,)+u)
        check(len(u)==3 and u[2]==1 and u[0]!=0,'next pair')
        points[j]=kummer_coords(u,g)
        g=add(scale(g,-1),scale(u,F(2,u[0])))
        check(g[0]==1,'parabola at base point')
    print('exact integral Kummer inputs',len(points),points[3],points[4],
          'max 100P bit length',max(x.bit_length() for x in points[100]),flush=True)
    return points,k_u

def monomial(z,exponent):
    a,b,c,d=exponent
    return z[0]**a*z[1]**b*z[2]**c*z[3]**d

def duplication(points):
    from itertools import product
    p=1000003
    check(all(p%k for k in range(2,isqrt(p)+1)),'prime for linear system')
    mon=[e for e in product(range(5),repeat=4) if sum(e)==4 and e!=(0,2,0,2)]
    check(len(mon)==34,'quartic basis')
    fixed=mon.index((0,0,0,4))
    def chart(j):
        inv=pow(points[j][0],-1,p)
        return [x*inv%p for x in points[j]]
    mat=[]
    for j in range(3,48):
        x,y=chart(j),chart(2*j)
        v=[monomial(x,e)%p for e in mon]
        for i in range(1,4):
            row=[-y[i]*c%p for c in v]+[0]*102
            row[34*i:34*(i+1)]=v
            row.append(-row.pop(102+fixed)%p)
            mat.append(row)
    n=len(mat)
    check(n==135 and all(len(row)==136 for row in mat),'matrix size')
    det=1
    for j in range(n):
        k=next(k for k in range(j,n) if mat[k][j])
        if j!=k:
            mat[j],mat[k]=mat[k],mat[j]
            det=-det
        det=det*mat[j][j]%p
        inv=pow(mat[j][j],-1,p)
        mat[j]=row=[x*inv%p for x in mat[j]]
        for k in range(n):
            if j!=k and mat[k][j]:
                factor=mat[k][j]
                mat[k]=[(x-factor*y)%p for x,y in zip(mat[k],row)]
    check(det in (410897,p-410897),'determinant '+str(det))
    coeffs=[(row[-1]+p//2)%p-p//2 for row in mat]
    coeffs.insert(102+fixed,1)
    norms=[sum(map(abs,coeffs[i:i+34])) for i in range(0,136,34)]
    check(norms==[192,352,304,294], 'quartic norms')
    print('det mod 1000003, norms',det,norms,flush=True)
    forms=[{e:v for e,v in zip(mon,coeffs[i:i+34]) if v} for i in range(0,136,34)]
    check([f.get((0,0,0,4),0) for f in forms]==[0,0,0,1],'normalization')
    for j in range(3,51):
        x=points[j]
        target=points[2*j]
        check(x[0]%p and target[0]%p,'affine on reduction')
        image=tuple(sum(a*monomial(x,e) for e,a in form.items()) for form in forms)
        check(image==target or image==tuple(-a for a in target),'integral duplication '+str(j))
    print('48/48 primitive vector identities through 100P',flush=True)
    return forms


def kummer_equation():
    """Eliminate the two ordinates, with s=x+y, t=xy, z=k_4."""
    from collections import Counter
    def times(a,b):
        r=Counter()
        for (i,j,k),x in a.items():
            for (u,v,w),y in b.items():
                r[i+u,j+v,k+w]+=x*y
        return r
    # T_d = x^d+y^d. N = f(x)f(y).
    t=[Counter({(0,0,0):2}),Counter({(1,0,0):1})]
    for i in range(2,6):
        v=times(t[-1],{(1,0,0):1})
        v.subtract(times(t[-2],{(0,1,0):1}))
        t.append(v)
    norm=Counter()
    for i,a in enumerate(curve28):
        norm[0,i,0]+=a*a
        for j in range(i):
            norm.update(times(t[i-j],{(0,j,0):a*curve28[j]}))
    g={(0,0,0):2,(1,0,0):1,(0,1,0):2,(1,1,0):1,(1,2,0):1,
       (2,0,1):-1,(0,1,1):4}
    rem=times(g,g)
    rem.subtract(times(norm,{(0,0,0):4}))
    eq={}
    while any(rem.values()):
        i,j,k=max(key for key,v in rem.items() if v)
        a=rem[i,j,k]
        check(i>=2 and 4>=i-2+j+k,'discriminant division')
        eq[4-(i-2+j+k),i-2,j,k]=a
        rem[i,j,k]=0
        rem[i-2,j+1,k]+=4*a
    check(eq[0,2,0,2]==1,'normalized equation')
    return eq

def evaluate_form(poly,z):
    return sum(c*monomial(z,m) for m,c in poly.items())

def bernstein_bound(eq,forms):
    """Each Bernstein numerator is exact, initially with denominator 12^3."""
    from itertools import product
    from math import comb
    grid=list(product(range(5),repeat=3))
    B=[[sum(comb(j,k)*2**k*(-1)**(j-k)*comb(i,k)*(12//comb(4,k))
            for k in range(min(i,j)+1)) for i in range(5)] for j in range(5)]
    def coefficients(poly,r):
        out=[0]*125
        for e,c in poly.items():
            a,b,d=e[:r]+e[r+1:]
            for z,(i,j,k) in enumerate(grid):
                out[z]+=c*B[a][i]*B[b][j]*B[d][k]
        return out
    def split(values,ax):
        step=(25,5,1)[ax]
        left,right=[0]*125,[0]*125
        for start in range(125):
            if start//step%5:
                continue
            a,b,c,d,e=values[start:start+5*step:step]
            middle=a+4*b+6*c+4*d+e
            left[start:start+5*step:step]=[16*a,8*(a+b),4*(a+2*b+c),2*(a+3*b+3*c+d),middle]
            right[start:start+5*step:step]=[middle,2*(b+3*c+3*d+e),4*(c+2*d+e),8*(d+e),16*e]
        return left,right
    def visit(vals,den,depth):
        if min(vals[0])>0 or max(vals[0])<0 or any(
                2*min(a)>den or 2*max(a)<-den for a in vals[1:]):
            return 1,depth
        check(depth<15,'depth limit reached with undecided box')
        parts=list(zip(*(split(v,depth%3) for v in vals)))
        l,d1=visit(parts[0],den*16,depth+1)
        r,d2=visit(parts[1],den*16,depth+1)
        return l+r,max(d1,d2)
    result=[visit([coefficients(f,r) for f in [eq]+forms],12**3,0) for r in range(4)]
    print('Bernstein charts (leaves,depth)',result,flush=True)
    check([n for n,d in result]==[19,46,50,137],'terminal counts')

def check_primitivity(eq,forms,pts,k_u):
    from itertools import product
    check(all(evaluate_form(eq,v)==0 for v in [*pts.values(),k_u]),'Kummer equation')
    others=[]
    for v in product((-1,0,1),repeat=4):
        if v==(0,0,0,1) or next((x for x in v if x),0)!=1 or evaluate_form(eq,v):
            continue
        others.append((v,max(abs(evaluate_form(f,v)) for f in forms)))
    check(len(others)==5 and min(n for _,n in others)>=4,'small Kummer vectors')
    print('five projective vectors and duplication norms',others,flush=True)
    check(352*2**9<2**27 and 4**27>2**9*352**4,'height test for P')
    check(41**27>2**9*max(map(abs,k_u))**3*352,'height test for U')


def height_intervals(forms,pts,k_u):
    """Section 29. Integer tests after exponentiation and rational log bounds."""
    from math import gcd
    def log_bounds(z):
        # For 1<=z<=2 sum positive terms of 2*atanh(t), t<=1/3.
        t=(F(z)-1)/(z+1)
        k=42
        check(0<=t<=F(1,3),'log argument')
        s=sum(2*t**(2*j+1)/(2*j+1) for j in range(k))
        return s,s+2*t**(2*k+1)/((2*k+1)*(1-t*t))
    ln2=log_bounds(2)
    def scaled_log(m,e):
        b=m.bit_length()-1
        x=log_bounds(F(m,2**b))
        return tuple(x[i]+(e+b)*ln2[i] for i in range(2))
    hi352=scaled_log(352,0)[1]
    def enclosing(z,e,word,lo,hi,tag):
        for _ in range(6):
            z=tuple(evaluate_form(f,z) for f in forms)
            check(gcd(*z)==1,'primitive at all six steps')
        n=max(map(abs,z))
        bits=n.bit_length()-13
        print(tag,'shift',bits,'leading bits',n>>bits,flush=True)
        check((bits,n>>bits)==(e,word),'thirteen leading bits')
        lo2=(scaled_log(word,e)[0]-ln2[1]/3)/4**6
        hi2=(scaled_log(word+1,e)[1]+hi352/3)/4**6
        check(F(lo)<=lo2<hi2<=F(hi),'height '+tag+' '+str((float(lo2),float(hi2))))
        # Use only the printed bounds for the subsequent comparisons.
        return F(lo),F(hi)
    p=enclosing((0,1,0,0),3229,4635,'0.5484332','0.5489669','P')
    u=enclosing(k_u,148767,5908,'25.1772167','25.1777504','U')
    reg=p[0]*u[0],p[1]*u[1]
    rel=u[0]/(41*p[1]),u[1]/(41*p[0])
    print('R and relative interval',tuple(map(float,reg)),tuple(map(float,rel)))
    check(F('13.8080')<=reg[0]<=reg[1]<=F('13.8218'),'regulator')
    check(F('1.1186')<=rel[0]<=rel[1]<=F('1.1198'),'relative ratio')
    return reg


def quintic_period():
    """Section 29. Real period for the genus-two Jacobian.
    All quadrature nodes and operations use outward rounding on a fixed
    decimal grid. The analytic tail estimate is the one in the paper.
    """
    from math import factorial
    D=10**90
    class I:
        def __init__(self,x=0,y=None):
            if isinstance(x,I):
                self.a,self.b=x.a,x.b
                return
            y=x if y is None else y
            self.a=F(x)*D//1
            self.b=-((-F(y))*D//1)
            check(self.a<=self.b,'interval direction')
        @classmethod
        def raw(cls,a,b):
            z=object.__new__(cls)
            z.a,z.b=a,b
            return z
        def lo(self):
            return F(self.a,D)
        def hi(self):
            return F(self.b,D)
        def mid(self):
            t=(self.a+self.b)//2
            return I.raw(t,t)
        def __neg__(self):
            return I.raw(-self.b,-self.a)
        def __add__(self,y):
            if not isinstance(y,I): y=I(y)
            return I.raw(self.a+y.a,self.b+y.b)
        __radd__=__add__
        def __sub__(self,y):
            return self+(-y)
        def __rsub__(self,y):
            return (-self)+y
        def __mul__(self,y):
            if not isinstance(y,I): y=I(y)
            cs=(self.a*y.a,self.a*y.b,self.b*y.a,self.b*y.b)
            return I.raw(min(cs)//D,-(-max(cs)//D))
        __rmul__=__mul__
        def __truediv__(self,y):
            if not isinstance(y,I): y=I(y)
            check(y.a>0,'positive denominator')
            return self*I.raw(D**2//y.b,-(-D**2//y.a))
        def sqrt(self):
            check(self.a>=0,'real square root')
            return I.raw(isqrt(self.a*D),isqrt(self.b*D)+1)
    class Z:
        def __init__(self,x=0,y=0):
            self.x,self.y=I(x),I(y)
        def __add__(self,w):
            if not isinstance(w,Z):w=Z(w)
            return Z(self.x+w.x,self.y+w.y)
        __radd__=__add__
        def __neg__(self):
            return Z(-self.x,-self.y)
        def __sub__(self,w):
            return self+(-w)
        def __mul__(self,w):
            if not isinstance(w,Z):w=Z(w)
            return Z(self.x*w.x-self.y*w.y,self.x*w.y+self.y*w.x)
        __rmul__=__mul__
        def norm(self):
            return self.x*self.x+self.y*self.y
        def conj(self):
            return Z(self.x,-self.y)
        def __truediv__(self,w):
            t=self*w.conj()
            n=w.norm()
            return Z(t.x/n,t.y/n)
        def sqrt(self):
            # Principal square root off the cut.
            u=((self.norm().sqrt()+self.x)/2).sqrt()
            check(u.a>0,'square root branch')
            return Z(u,self.y/(2*u))
    radius=F(1,10**34)
    def newton(re,im):
        c=z=Z(F(re,1000),F(im,1000))
        def values(w):
            return ((((w*w+1)*w+1)*w+1)*w+1,((5*w*w+3)*w+2)*w+1)
        for _ in range(4):
            y,dy=values(c)
            t=c-y/dy
            c=Z(t.x.mid(),t.y.mid() if im else 0)
        y,dy=values(c)
        check((c-z).norm().hi()<(F(1,1000)-radius)**2,'seed accuracy')
        check(c.norm().hi()<F(9,4) and y.norm().hi()<F(1,10**80) and dy.norm().lo()>9,
              'residual after Newton')
        check(20*F(8,5)**3+6*F(8,5)+2<200 and F(1,10**40)+100*radius**2<3*radius,
              'root disk inequalities')
        dr=I(-radius,radius)
        return Z(c.x+dr,c.y+dr if im else 0)
    r=newton(-800,0)
    aa=newton(-262,873)
    bb=newton(662,1032)
    roots=[r,aa,bb,aa.conj(),bb.conj()]
    for i,u in enumerate(roots):
        for v in roots[:i]:
            check((u-v).norm().lo()>F(1,100),'disjoint disks')
    # Bound 1.8*sinh(1/4)/2 by a series with positive remainder majorant.
    z=F(1,4)
    upper=sum(z**k/factorial(k) for k in range(1,20,2))+2*z**21/factorial(21)
    check(F(9,10)*upper<F(23,100),'strip margin')
    check((F(3,2)+F(23,100))**2<10000*F(17,100)**3,'integrand bound')
    # cos(pi/128) by six half-angles, then exact Chebyshev recurrence.
    c=I(0)
    for _ in range(6):
        c=((1+c)/2).sqrt()
    cosine=[I(1),c]
    for j in range(2,65):
        cosine.append(2*c*cosine[-1]-cosine[-2])
    check(cosine[-1].a<=0<=cosine[-1].b,'cos(pi/2)')
    def sin2(j):
        j=min(j,256-j)
        v=cosine[j] if j<=64 else -cosine[128-j]
        return (1-v)/2
    pi=I(*pi_bounds())
    exp_lower=sum(F(64**j,factorial(j)) for j in range(140))
    err=400*pi.hi()/(exp_lower-1)
    check(err<F(1,10**23),'trapezoid tail')
    def column(beta):
        others=[u for u in roots if u is not r and u is not beta]
        v=beta-r
        check(v.norm().hi()<F(9,5)**2,'length')
        prod=Z(-1)
        for gamma in others:
            g=gamma-r
            projection=(g*v.conj()).x/v.norm()
            t=I(max(0,min(1,projection.lo())),max(0,min(1,projection.hi())))
            check((g-v*t).norm().lo()>F(2,5)**2,'segment clearance')
            prod=prod*(r-gamma)
        start=prod.sqrt()
        a=b=I(0)
        for j in range(256):
            x=r+v*sin2(j)
            q=start
            for gamma in others:
                q=q*((x-gamma)/(r-gamma)).sqrt()
            a=a+(Z(1)/q).x
            b=b+(x/q).x
        return tuple((pi/128)*e+I(-err,err) for e in (a,b))
    col1,col2=column(aa),column(bb)
    targets=['2.0862680153100859','-2.5255304106600472','4.5172358050786898','-1.0690299716846257']
    def show(x):
        return str(x.a//(D//10**21))+','+str(-(-x.b//(D//10**21)))
    print('column enclosures in units 1e-21',list(map(show,col1+col2)))
    for v,t in zip(col1+col2,targets):
        check(F(t)-F(1,10**16)<v.lo()<=v.hi()<F(t)+F(1,10**16),'printed column')
    area=col1[0]*col2[1]-col1[1]*col2[0]
    print('period enclosure in units 1e-21',show(area))
    check(F('9.178133360515')<area.lo()<=area.hi()<F('9.178133360516'),'period digits')
    return area.lo(),area.hi()


def absolute_interval(reg,omega):
    low=reg[0]*omega[0]**2/41
    high=reg[1]*omega[1]**2/41
    check(F('28.3698')<=low<=high<=F('28.3981'),'absolute L interval after division')
    print('enclosure for real period squared times regulator / 41',
          low*10**10//1,-(-high*10**10//1),'in units of 1e-10')
    check(41*97==3977 and 4**4==16**2==256,'biquadratic correction')


"""Optional recheck of the source table cited in §28, never executing its loader."""
import hashlib
import json
from urllib.request import urlopen,Request

def read(path,expected):
    root="https://raw.githubusercontent.com/AndrewVSutherland/g2c-data/6b778d1f56a2105e16a5c62476042a7f66f71c4b/"
    with urlopen(Request(root+path,headers={'User-Agent':'Translation-table-check/1.0'}),timeout=65) as f:
        data=f.read(60000000)
    got=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    if got!=expected:
        raise RuntimeError((path,len(data),got,expected))
    print(path,got,len(data),hashlib.sha256(data).hexdigest())
    return data.decode('utf-8').splitlines()

def database():
    lines=read('gce_1000000_lmfdb.txt','3c4bef663158c3558245bb8a86c3ac3b67126683')
    loader=read('loadcurves.py','910facbba654392ad42212a9a2c7dfc2711ec841')
    print(len(lines),'curves;',len(loader),'lines of loader')
    by_conductor={}
    by_class_disc={}
    for row,line in enumerate(lines,1):
        parts=line.split(':')
        disc,cond,identifier=map(int,parts[:3])
        seen=by_conductor.setdefault(cond,{})
        if identifier not in seen:
            seen[identifier]=chr(ord('a')+len(seen))
        key=f"{cond}.{seen[identifier]}.{disc}"
        by_class_disc[key]=by_class_disc.get(key,0)+1
        label=key+'.'+str(by_class_disc[key])
        if row==42204:
            data=label,identifier,parts[3],json.loads(parts[11]),int(parts[12])
            expect='588032.b.588032.1',1117239511657962167,'[x^5+x^3+x^2+x+1,0]',[],1
            if data!=expect:
                raise ValueError(data)
            print(row,data)
            print('earlier hashes on the same conductor and this one:',list(seen))
            print('SHA256 of row excluding line ending',hashlib.sha256(line.encode()).hexdigest())
            return json.loads(parts[16])
    raise ValueError('row 42204 missing')


def run():
    """Check specific finite data from the pinned TeX. Not a verification of the proofs."""
    import argparse
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,help='path to the original 0764 build/main.tex')
    parser.add_argument('--database',action='store_true',
                        help='also fetch the two hash-pinned public g2c-data files for §28')
    opts=parser.parse_args()
    src=opts.source or Path(__file__).resolve().parents[2]/'original/0764/build/main.tex'
    sha=hashlib.sha256(src.read_bytes()).hexdigest()
    check(sha=='889a1afc9872aa783b6d3a0b364709e44f27f34dfe6f414ed85879bacedcd347','source SHA256 '+sha)
    print('English main.tex SHA256',sha)
    table=database() if opts.database else None
    periods()
    residue()
    surface()
    quintic()
    modular_symbols(True)
    trace_values()
    density()
    prime_table()
    chart_curve(src)
    markings()
    incomplete_data(src)
    point_lattice()
    points,k_u=kummer_inputs(finite_layers(table))
    forms=duplication(points)
    eq=kummer_equation()
    check_primitivity(eq,forms,points,k_u)
    bernstein_bound(eq,forms)
    reg=height_intervals(forms,points,k_u)
    omega=quintic_period()
    absolute_interval(reg,omega)
    print('Finite checks complete. Database check:', 'yes' if opts.database else 'not requested')


if __name__=='__main__':
    run()

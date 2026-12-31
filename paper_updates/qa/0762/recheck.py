"""Finite calculations for paper 0762. These checks do not prove the general theorems."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import acos, atan, ceil, comb, cos, exp, factorial, floor, fsum, gcd, inf, isclose, isqrt, log, pi, prod, sin, sqrt
from pathlib import Path


def check(ok, name):
    if not ok:
        raise ValueError(name)


# Sections 1, 4 and 6. Elliptic Euler factors, the cubic field example and its two reductions.
def opening_762():
    # Elements of Z[sqrt(2)] are pairs. Compute the norm of the
    # discriminant directly from x(x-1)(x-b)-b^4, b = -1+sqrt(2).
    def mul(*args):
        a,b = 1,0
        for c,d in args:
            a,b = a*c+2*b*d, a*d+b*c
        return (a,b)
    def add(*args):
        return tuple(sum(col) for col in zip(*args))
    b = (-1,1)
    one = (1,0)
    B = mul((-1,0),add(one,b))
    C = b
    D = mul((-1,0),b,b,b,b)
    disc = add(mul(B,B,C,C),mul((-4,0),C,C,C),mul((-4,0),B,B,B,D),
               mul((-27,0),D,D),mul((18,0),B,C,D))
    u,v = disc
    norm = u*u-2*v*v
    check(disc==(-14309,10118) and norm==-367,'cubic discriminant')
    # The two signs follow without rounding, since 2*v^2>u^2 and v>0.
    check(v>0 and 2*v*v>u*u,'discriminant signs')
    check([t[0]%2 for t in (one,B,C,D)]==[1,0,1,1] and
          all((x**3+x+1)%2 for x in (0,1)), 'mod sqrt(2)')
    print('Cubic discriminant and norm:',disc,norm)
    traces = []
    for z in (2,3):
        check((z*z+2*z-1)%7==0 and z*(z-1)%7, 'good reduction')
        check(all((x*(x-1)*(x-z)-z**4)%7 for x in range(7)), 'irreducible cubic mod 7')
        n = 1+sum((y*y-x*(x-1)*(x-z))%7==0 for x,y in product(range(7),repeat=2))
        a = 8-n
        traces.append(a)
        s,t = 2,a
        for j in range(1,129):
            check(t%7==pow(a,j,7),'trace congruence mod 7')
            s,t = t,a*t-7*s
    check(traces==[0,4],'traces at the two primes over 7')
    print('Two traces above 7:',traces,'recurrence tests:',256)
    # R0 and its twist by 5, excluding 2 and 5. Evaluate the determinant
    # with a rational companion matrix having trace a_p/p, determinant 1/p.
    count=0
    for p in (3,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        tr = []
        for d in (1,5):
            n=1+sum((y*y-x**3+d*d*x)%p==0 for x,y in product(range(p),repeat=2))
            a=p+1-n
            tr.append(a)
            check(abs(a)<=isqrt(4*p) and 1-F(a,p)+F(1,p)==F(n,p),'Euler value')
            for q in (F(1),F(1,p),F(1,p*p),F(2,3),F(-2)):
                x,y,z,w=0,-F(1,p),1,F(a,p)
                check((1-q*x)*(1-q*w)-q*q*y*z==1-a*q/p+q*q/p,'local determinant')
                count+=1
        check(tr[1]==tr[0]*(1 if pow(5,(p-1)//2,p)==1 else -1),'twist by 5')
    print('Rational Euler determinants:',count)


# Sections 2–4. Local measures, orbit weights and the crossing diagram. All tests are finite.
def measures_762():
    tests=0
    for p,d in product((2,3,5,7,11),range(1,4)):
        for places in (((2,1,2,5),),((1,1,2,4),(1,1,1,8)),((3,1,4,4),(1,2,1,6)),
                       ((4,2,2,7),(1,3,3,25),(2,1,1,4))):
            dim=d*sum(e*f for e,f,_,_ in places)
            n=prod(p**(f*(e-1)*d)*a for e,f,_,a in places)
            c=prod(j for _,_,j,_ in places)
            lhs=F(c*n,p**dim)
            rhs=prod(F(a*j,p**(f*d)) for _,f,j,a in places)
            check(lhs==rhs,'restriction of scalars: masses')
            tests+=1
    for n,m,k in product(range(1,10),repeat=3):
        # Purely formal restriction with n conjugates, then m repetitions.
        w=F(7,11)*k
        check(F(n*w,n)==F(m*n*w,m*n) and m*n*w-m*(n*w)==0,'orbit weights')
    print('Measure products:',tests,'orbit cancellations:',9**3)


def realplaces_762():
    # f(x) = x^3 - x - 17 + (12 + x - x^2)*sqrt(2).
    # Use exact comparisons and both signs of sqrt(2) around rounded points.
    def sign(a,b):
        if a<0:return -sign(-a,-b)
        if b>=0:return int(a>0 or b>0)
        return 1 if a*a>2*b*b else -1
    def fsign(x,s):
        return sign(x**3-x-17,s*(12+x-x*x))
    # +/- half of one unit in the fifth decimal place.
    for s,centers in ((1,(10757,26195,104469)),(-1,(304429,))):
        for k in centers:
            lo,hi=F(2*k-1,200000),F(2*k+1,200000)
            check(fsign(lo,s)*fsign(hi,s)==-1,'marked crossing')
    # b^2=3-2 sqrt(2), b=sqrt(2)-1. Locate each root relative
    # to 0, 1, b and b^2, to check the order and signs of the four units.
    signs=[]
    for k,s in ((10757,1),(26195,1),(104469,1),(304429,-1)):
        a=F(k,100000)
        rows=[]
        for x in (a-F(1,200000),a+F(1,200000)):
            check((sign(x+1,-s)<0)==(k in (10757,26195)), 'root vs b')
            rows.append((-1,sign(-1,s),sign(x-1,0),sign(x-3,2*s)))
        check(rows[0]==rows[1] and sign(a,0)>0,'sign interval')
        signs.append(rows[0])
    vec=[tuple(int(z<0) for z in t) for t in zip(*signs)]
    check(vec==[(1,1,1,1),(0,0,0,1),(1,1,0,0),(1,0,0,1)],'unit signatures')
    span={tuple(sum(a*b for a,b in zip(c,x))%2 for x in zip(*vec))
          for c in product(range(2),repeat=4)}
    check(len(span)==16,'full signature rank')
    # Use the smaller lower bound pi > 3.14, and square both positive sides.
    check((F(400,314)*F(factorial(6),6**6))**2*(8**3*367)<9**2,'Minkowski bound')
    check(F(1,2)*F(2,2**3)*F(4**6,4**2)==32,'derivative factor')
    print('Four crossing intervals; signatures:',len(span),'Minkowski bound < 9, multiplier 32')


def residue_762():
    # F_7[X]/(X^3-(1+b)X^2+bX-b^4) for the two reductions.
    orders=[]
    twist=[]
    for b in (2,3):
        def mul(x,y):
            z=[0]*5
            for i,r in enumerate(x):
                for j,t in enumerate(y):
                    z[i+j]+=r*t
            for i in (4,3):
                z[i-1]+=(1+b)*z[i]
                z[i-2]-=b*z[i]
                z[i-3]+=b**4*z[i]
            return tuple(q%7 for q in z[:3])
        def sub(x,c):
            return ((x[0]-c)%7,x[1],x[2])
        field=list(product(range(7),repeat=3))
        squares={}
        for y in field:
            v=mul(y,y)
            squares[v]=squares.get(v,0)+1
        order=1+sum(squares.get(mul(mul(x,sub(x,1)),sub(x,b)),0) for x in field)
        orders.append(order)
        a=0 if b==2 else 4
        check(order==344-(a**3-21*a),'degree-three trace')
        twist.append(1+sum((y*y-x*(x-b)*(x-b*b))%7==0 for x,y in product(range(7),repeat=2)))
    check(orders==[344,364] and gcd(*orders)==4,'orders at 7')
    check(twist==[8,12] and gcd(*twist)==4,'twist orders')
    check(-3*sum(8-z for z in (8,4))==-12,'linear term of Euler quotient')
    print('Orders over F_(7^3):',orders,'twist over F_7:',twist)


# Sections 5–7. Rank-one scalings, cochain signs, a depth cutoff and an undetected factor.
def systems_762():
    # Signed normalized determinant contribution from a nonzero rational
    # change of frame at infinity and at each relevant finite place.
    def pabs(n,p):
        v=1
        while n%p==0:
            n//=p
            v*=p
        return F(1,v)
    count=0
    for u,v in product(range(1,20),repeat=2):
        factors=[pabs(u,p)/pabs(v,p) for p in (2,3,5,7,11,13,17,19)]
        check(F(u,v)*prod(factors)==1,'frame scaling')
        count+=1
    # Model the cochain on a simplex with last insertion positive.
    # Put the earliest vertex at the center, transport using a ratio of powers.
    def d(c):
        def at(face):
            def term(i):
                sub=face[:i]+face[i+1:]
                return (-1)**(len(face)-1-i)*F(2)**(sub[0]-face[0])*c(sub)
            return sum(term(i) for i in range(len(face)))
        return at
    def c(face):
        return sum((v-2)**(i+1) for i,v in enumerate(face))
    check(d(c)((0,2))==c((0,))-4*c((2,)),'sign on oriented edge')
    faces=0
    for n in range(3,10):
        for face in combinations(range(9),n):
            check(d(d(c))(face)==0,'double insertion')
            faces+=1
    check(faces==sum(comb(9,k) for k in range(3,10)),'face count')
    depths=0
    for t,r,nu in product((1,3,7),range(1,9),range(1,33)):
        # d_nu is the least squared integer with r*sqrt(d_nu)>=nu.
        k=(nu+r-1)//r
        check((t*k-(t+r)*k)<=-nu and (k-1)*r<nu,'ultrafilter level loss')
        depths+=1
    print('Product scalings:',count,'double insertions:',faces,'depth checks:',depths)


def moving_762():
    # epsilon=1/100, F in q=exp(-z). Its two simple conjugate roots
    # have product 100, hence modulus 10 (> e^2, since e<3).
    eps=F(1,100)
    check(0<eps<F(1,3**4) and eps*eps<4*eps and 1/eps==100, 'two roots')
    samples=0
    for i,j,T in product(range(1,20),range(-12,13),range(1,9)):
        # Use integer real and imaginary coordinates i and j for t.
        den=(i+T)**2+j*j
        w2=F((i-T)**2+j*j,den)
        check(0<=w2<1 and 1-w2==F(4*i*T,den),'Cayley norm identity')
        samples+=1
    for k in range(1,100):
        eta=F(k,100)
        rho=eta/4
        check(2*rho/(1-rho)<eta,'inner circle maps inside moving disk')
    print('Undetected factor: modulus 10; disk identities:',samples,'circle bounds:',99)


# Sections 8–9. A formal-tail homotopy, phase projections, winding numbers and switches.
def tail_762():
    # d maps head i to echo i minus w_i times echo 2i; truncate at D.
    # g returns an echo to the corresponding head. Check dH=Hd=1-K^(m+1)
    # separately on heads and echoes, also for partial sums before stabilization.
    def add(x,y,s=1):
        a=x.copy()
        for k,v in y.items():
            a[k]=a.get(k,0)+s*v
        return {k:v for k,v in a.items() if v}
    def shift(x):
        return {2*i:v*F(2*i-3,i+1) for i,v in x.items() if 2*i<D}
    def differential(x):
        return add(x,shift(x),-1)
    def h(x,m):
        a={}
        for _ in range(m+1):
            a=add(a,x)
            x=shift(x)
        return a,x
    tests=0
    for D in (13,31,64,99,129):
        for i in range(1,D):
            x={i:F(1)}
            for m in range(D.bit_length()+1):
                y,t=h(x,m)
                check(differential(y)==add(x,t,-1)==h(differential(x),m)[0],'tail contraction')
                tests+=1
            check(not t,'stabilization')
    print('Weighted contraction identities:',tests)


def windings_762():
    tests=0
    for l in (7,13,16):
        for i,j,o in product(range(l),repeat=3):
            ti,tj=(i-o)%l,(j-o)%l
            ei,ej=(ti+o-i)//l,(tj+o-j)//l
            check(ei==int(i<o) and ej==int(j<o),'phase carry')
            for k in (-2,-1,0,1,2):
                t=i-j+k*l
                # Compute lift and both changes of base vertex independently.
                check(-ei+k+ej==F(t+tj-ti,l),'transport via spare vertex')
                check((t+j-i)//l==k and (-t+i-j)//l==-k,'reversing switch')
                tests+=1
    for l in (7,11,17):
        for eps in (F(1,100),F(1,11),F(1,2)):
            i,j,t=eps,l-eps,2*eps
            check((t+j-i)/l==1 and (-t+i-j)/l==-1,'short crossing')
    for n in (7,13,19):
        for i in range(1,n):
            a=F(i,n)
            for m in range(1,20):
                check((floor(a*2**m)+floor(-a*2**m))%2==1,'digit off dyadic walls')
    print('Switch exponents:',tests,'short crossings:',9,'digit complements:',36*19)


# Sections 10–11. Carries, translation splitting, pair counts, finite Euler products.
def pins_762():
    seen = set()
    trials = 0
    for period in (F(7,5), F(13,8), F(17,9)):
        for i, j, h, m in product(range(11),range(11),range(-2,3),range(10)):
            a, b, c = (2**m * period * v for v in (F(i,11), F(j,11), h))
            t = a - b + c
            parts = tuple(map(floor, (t,a,b,c)))
            d = parts[0]-parts[1]+parts[2]-parts[3]
            check(d==floor(a%1+c%1-b%1), "binary carry")
            low = [v%4 for v in parts]
            check({0:0,1:1,3:-1}[(low[0]-low[1]+low[2]-low[3])%4]==d,"two bits")
            seen.add(d)
            trials += 1
    check(seen=={-1,0,1},"carry range")
    steps=0
    for M in (F(1), F(-1), F(-5,3), F(2,7)):
        for pivot in range(-6,7):
            y={k:F(k**3-4*k+3,abs(k)+1) for k in range(-15,16)}
            x={pivot:F(0)}
            for k in range(pivot+1,16):
                x[k]=M*x[k-1]+y[k]
            for k in range(pivot,-16,-1):
                x[k-1]=(x[k]-y[k])/M
            for k in y:
                check(x[k]-M*x[k-1]==y[k],"translation orbit")
                steps+=1
    # Finite label models. Include dependent pairwise independent bits,
    # with the last bit determined by the preceding ones.
    cases=0
    def moments(n,e,k,N,tuples):
        lam=F(e,n)
        count=first=second=0
        for labels in tuples:
            f=[labels.count(a) for a in range(k)]
            first+=sum(f)
            second+=sum(v*v for v in f)
            count+=1
        check(F(first,N*count)==k*lam, "single pin")
        check(F(second,count)==N*k*lam+N*(N-1)*k*lam**2,"diagonal and other pairs")
        var=F(second,count*N*N)-2*lam*F(first,count*N)+k*lam**2
        check(var==k*lam*(1-lam)/N, "empirical moment")
    for n,e,k in ((2,1,2),(3,1,2),(4,2,2),(5,2,2),(6,1,3)):
        for N in range(1,7):
            moments(n,e,k,N,product([j//e for j in range(n)], repeat=N))
            cases+=1
    for N in range(3,11):
        for bit in (0,1):
            moments(2,1,2,N,(v+((sum(v)+bit)%2,) for v in product(range(2),repeat=N-1)))
            cases+=1
    # Signed multiplicities 1,-3. Check the change in the Euler logarithm
    # by omitting a finite set of factors in two distinct orders.
    changes=0
    for s in range(2,10):
        primes=(2,3,5,7,11,13)
        D={p:(1-F(1,p**(3*s)))/(1-F(1,p**s))**3 for p in primes}
        for order in (primes,primes[::-1]):
            U=F(1)
            for p in primes:
                U/=D[p]
            for p in order:
                after=U*D[p]
                check(isclose(2*log(after)-2*log(U),2*log(D[p]),abs_tol=1e-14),"Euler change")
                U=after
                changes+=1
            check(U==1,"empty product")
    print("762 carries",trials,"orbit equations",steps,"moments",cases,"Euler changes",changes)


# Sections 12–13. Reading durations, generalized inverses and vanishing projectors.
def reflection_762():
    duration=0
    for T,c,beta,D in product((1,2,5,25,1000),(1,5,7),(0.5,1,3),range(25)):
        f=1+T*T/log(2+T)
        t=D+max(beta*c,D/f)
        if D==0:
            check(t==beta*c,"zero width")
        if D>=beta*c:
            check(t<=2*D,"long duration")
        duration+=1

    def mul(A,B):
        return [[sum(x*y for x,y in zip(r,c,strict=True)) for c in zip(*B)] for r in A]
    def plus(A,B,a=1):
        return [[x+a*y for x,y in zip(r,s,strict=True)] for r,s in zip(A,B,strict=True)]
    def sub(A,B):
        return plus(A,B,-1)
    def eye(n):
        return [[F(i==j) for j in range(n)] for i in range(n)]
    def rk(A):
        a=[row[:] for row in A]
        r=0
        for col in range(len(a[0])):
            k=next((i for i in range(r,len(a)) if a[i][col]),None)
            if k is None:
                continue
            a[r],a[k]=a[k],a[r]
            for i in range(r+1,len(a)):
                q=F(a[i][col],a[r][col])
                a[i]=[x-q*y for x,y in zip(a[i],a[r])]
            r+=1
        return r
    # Rectangular maps of several ranks. End the list of approximate
    # inverses by a generalized inverse. Compare both terms separately.
    ncases=low=0
    for m,n in product(range(1,5),repeat=2):
        for r in range(min(m,n)+1):
            f=[[F(i+2) if i==j and i<r else F(0) for j in range(n)] for i in range(m)]
            inv=[[F(1,j+2) if i==j and j<r else F(0) for j in range(m)] for i in range(n)]
            s=[[F(0)]*m for _ in range(n)]
            for j in range(4):
                perturb=[[F((i+1)*(k+1),3+j) if i+j<r and j<3 else F(0)
                          for k in range(m)] for i in range(n)]
                t=plus(inv,perturb)
                res=sub(f,mul(mul(f,s),f))
                new=plus(s,mul(mul(t,res),t))
                err=sub(f,mul(mul(f,t),f))
                first=mul(sub(eye(m),mul(f,t)),res)
                second=mul(mul(mul(f,t),res),sub(eye(n),mul(t,f)))
                after=sub(f,mul(mul(f,new),f))
                check(after==plus(first,second),"error decomposition")
                check(max(rk(first),rk(second))<=rk(err),"rank of error terms")
                check(rk(after)<=2*rk(err),"new rank bound")
                ncases+=1
                low+=0<rk(err)<r
                s=new
            check(mul(mul(f,s),f)==f,"generalized inverse")
    # Two retractions of a common summand need not be equal.
    projectors=0
    for i,j,k,l in product(range(-2,3),repeat=4):
        def p(a,b):
            return [[1,0,a],[0,1,b],[0,0,0]]
        X=p(i,j)
        Y=p(k,l)
        check(mul(X,Y)==Y and mul(Y,X)==X,"vanishing projectors")
        projectors+=1
    check(low>0,"proper intermediate rank")
    print("762 durations",duration,"inverse steps",ncases,"proper rank",low,"projectors",projectors)


# Section 14. Fiber selectors, p-adic disk bounds and localization.
def masks_762():
    # On a disjoint union of double covers retain all lifts on a chosen
    # side, intersect with the choice reversed on all other pairs.
    sets=0
    for d in range(1,7):
        base=list(product(range(d),range(2)))
        for t in (1,2,3,5):
            top=list(product(base,range(t)))
            for x in base:
                A={(a,k) for a,k in top if a[1]==x[1]}
                B={(a,k) for a,k in top if (a[1]==x[1])==(a[0]==x[0])}
                check(A&B=={(x,k) for k in range(t)},"coarse mask")
                sets+=1
    # Exact absolute values of binom(1/e,j) for e | n. After shrinking
    # by p^(-2 v_p(n)) check the scaled bound, including p=2.
    def vp(a,p):
        if not a:
            raise ValueError("zero valuation input")
        k=0
        while a%p==0:
            k+=1
            a//=p
        return k
    vals=0
    for n in range(2,21):
        for e in range(2,n+1):
            if n%e:
                continue
            c=F(1)
            for j in range(1,33):
                c*=F(1-(j-1)*e,e*j)
                for p in (2,3,5,7):
                    v=vp(n,p)
                    a=vp(c.numerator,p)-vp(c.denominator,p)
                    if e%p:
                        check(a>=0,"integral binomial")
                    else:
                        check(-a<=j*v+vp(factorial(j),p)<=j*(v+F(1,p-1)),"binomial estimate")
                    check(a+2*j*v>=0,"disk loss")
                    vals+=1
    # Test the trace bound for diagonal positive contractions. Include
    # eigenvalues exactly on the threshold.
    spectra=0
    for m in (2,3,5,7):
        coeff=(0,1,2,m,2*m)
        for diag in product(coeff,repeat=4):
            k=sum(x>=2 for x in diag)
            check(sum(diag)<=k*2*m+(len(diag)-k)*2,"trace fraction")
            spectra+=1
    check(F(2,3)+F(1,4)==F(11,12)<1,"enlarged depth")
    print("762 coarse selections",sets,"binomial estimates",vals,"trace tests",spectra)


# Section 15. Column weights, binary differences, the rank exponent and contractions.
def columns_762():
    # Rank-one model on R/Z. A lift of the focus point has
    # coordinate (j+1/m)/N. Do not cancel m modulo N.
    reductions=shared=bits=focus=0
    for N in range(2,18):
        for i,j in product(range(N),repeat=2):
            check(j-i==sum(2**r*((j>>r)%2-(i>>r)%2) for r in range(N.bit_length())),"digits")
            bits+=1
            for m in (2,3,4,5,7,12):
                w=m*(j-i)+1
                a,b=F(i,N),(j+F(1,m))/N
                check(w==N*m*(b-a),"integral lift")
                if i==j:
                    check(w==1,"focus coefficient")
                    focus+=1
                for l in range(2,N+1):
                    if N%l:
                        continue
                    y=(b*(N//l))%1
                    x=(a*(N//l))%1
                    check(F(w%l,l)==m*(y-x)%1,"coarse weight")
                    reductions+=1
                    shared+=gcd(m,N)>1
    check(shared>0,"shared divisors")
    # Cube both sides of the weighted minimum estimate, w=t^2.
    ranks=0
    for t,r in product([F(2)**a for a in range(-30,31)],range(91)):
        h=F(1,2**r)
        check(min(t*t,h/t)**3<=h*h,"geometric mean")
        ranks+=1
    # Primitive integral alternating form in dimension two.
    # E(gx,gy) = det(g)E(x,y), also modulo factors of a scaled form.
    def det(x,y):
        return x[0]*y[1]-x[1]*y[0]
    count=0
    for a,b,c,d in product(range(-2,3),repeat=4):
        g=((a,b),(c,d))
        u,v=(a,c),(b,d)
        for x,y in (((1,0),(0,1)),((-2,5),(1,7))):
            def act(z):
                return tuple(z[0]*u[k]+z[1]*v[k] for k in range(2))
            lhs=12*det(act(x),act(y))
            rhs=det(*g)*det(x,y)
            check(lhs==12*rhs,"polarization")
            for l in (2,3,4,6):
                check((lhs//12)%l==rhs%l,"before reduction")
                count+=1
    print("762 reductions",reductions,"shared",shared,"focus",focus,"digits",bits,"ranks",ranks,"contractions",count)


# Section 16. Exact image and torsion counts, window exponents and prefix preservation.
def reduction_762():
    # Integer diagonal maps on two free summands. The torsion subgroup
    # paired with the finite kernel is counted independently.
    tests=0
    for Q in range(2,22):
        for a,b in product((0,1,2,6,10,15),repeat=2):
            im={(a*x%Q,b*y%Q) for x in range(Q) for y in range(Q)}
            rank=int(a!=0)+int(b!=0)
            torsion=1
            for c in (a,b):
                if c:
                    torsion*=sum(Q*x%c==0 for x in range(c))
            check(len(im)*torsion==Q**rank,"rank loss")
            tests+=1
    windows=0
    for p,D,n,m in product((2,3,5,7),range(1,5),range(1,8),(64,81,128)):
        # c=1, c_m=m^2, w=c/(8 C_2 D). Normalize s by log p.
        # Vary the first frequency within [1,p), using a rational grid.
        for j in range(5):
            a=1+F(j*(p-1),5)
            count=expo=0
            while a<m*m:
                count+=1
                expo+=ceil(F(m,8*D)/a)
                a*=p
            check(expo<=count+F(m,4*D)<m-n,"window exponent")
            windows+=1
    # r0(x,y,z)=(x+b*z,y+c*z); s(t)=(t,a*t);
    # Ra(x,y)=(x,y,0), Rd(x,y)=x, tau is the first coordinate.
    checks=0
    for a,b,c in product(range(-2,3),repeat=3):
        def r(x,y,z):
            r1,r2=x+b*z,y+c*z
            err=x-r1
            return r1+err,r2+a*err
        for x,y,z in product(range(-2,3),repeat=3):
            check(r(x,y,0)==(x,y) and r(x,y,z)[0]==x,"two retraction identities")
            checks+=1
    print("762 rank loss",tests,"frequency windows",windows,"prefix tests",checks)


# Section 17. Diagonal color blocks, geometric sums and affine refinement.
def continuation_762():
    # In each progression the sum of selected shifts is at most twice
    # the largest; any nonempty product advances outside its color cell.
    masks=colors=0
    for K in (2,3,5,8,13):
        shifts=([F(1,2**j) for j in range(4)]+[F(K+1,16*K**j) for j in range(4)])
        for subset in product((0,1),repeat=len(shifts)):
            select=[u for u,b in zip(shifts,subset) if b]
            if select:
                U=max(select)
                check(U<=sum(select)<=4*U,"geometric sums")
                check(32*sum(select)<511*U/2,"next color distance")
                masks+=1
    # Scaled grid in units U/2. Each possible forward displacement in
    # [U,128U] avoids every cell having the starting color.
    for j,k in product(range(512),range(2,257)):
        check((j+k)%512!=j,"diagonal cell exclusion")
        colors+=1

    def I(n):
        return [[int(i==j) for j in range(n)] for i in range(n)]
    def mul(a,b):
        return [[sum(x*y for x,y in zip(r,c,strict=True)) for c in zip(*b)] for r in a]
    def add(a,b,d=1):
        return [[x+d*y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)]
    def sub(a,b):
        return add(a,b,-1)
    def rank(A):
        a,b,c=A
        return 2 if any(x[0]*y[1]!=x[1]*y[0] for x,y in ((a,b),(a,c),(b,c))) else int(any(map(any,A)))
    # R_s: Q^2 -> Q^3, R_l: Q^2 -> Q^4, tau = truncation.
    # The rank test uses the first three rows; tau is monic on R_l V.
    R=[[1,0],[0,1],[2,1],[-1,3]]
    S=R[:3]
    Q=[[1,0,0],[0,1,0]]
    Ql=[r+[0] for r in Q]
    tau=[r+[0] for r in I(3)]
    exact=mul(R,Q)
    def defect(A):
        return sub(R,mul(A,S))
    def size(T):
        return rank(T[:3])
    def trial(a,b,c):
        return mul(R,[[1+a,0,b],[0,1+c,0]])
    trials=[trial(F(i,2),F(j,3),F(k,4)) for i,j,k in product(range(-1,2),repeat=3)]
    count=0
    for A,B in product(trials,trials):
        G=sub(I(4),mul(A,tau))
        C=add(A,mul(G,B))
        change=sub(C,A)
        check(change==mul(mul(defect(A),Ql),B),"affine change")
        check(defect(C)==mul(G,defect(B)),"new defect")
        # change has three columns; compare just the two independent
        # coordinate rows, using their transpose to compute the rank.
        check(rank(list(zip(*change[:2])))<=size(defect(A)),"previous defect controls change")
        check(size(defect(C))<=size(defect(B)),"fresh defect controls error")
        terminal=add(C,mul(sub(I(4),mul(C,tau)),exact))
        check(mul(terminal,S)==R,"last refinement")
        count+=1
    print("762 nonempty shifts",masks,"colors",colors,"affine corrections",count)


# Section 18. Projectors, thickness, inverse transports and triangular slices.
def descent_762():
    def unit(n):
        return [[int(r==s) for s in range(n)] for r in range(n)]
    def scale(c,A):
        return [[c*x for x in r] for r in A]
    def add(A,B,c=1):
        return [[x+c*y for x,y in zip(r,s,strict=True)] for r,s in zip(A,B,strict=True)]
    def mul(A,B):
        return [[sum(x*y for x,y in zip(r,s,strict=True)) for s in zip(*B)] for r in A]
    def det(A):
        return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    def rk(A):
        return 2 if det(A) else int(any(map(any,A)))
    I=unit(2)
    i=[[1],[0]]
    p=[[0,1]]
    def ip(A):
        return int(any(map(any,mul(add(A,I,-1),i))))
    def qp(A):
        return int(any(mul(p,A)[0]))
    M=[[[a,b],[c,d]] for a,b,c,d in product(range(-1,2),repeat=4)]
    count=inv=0
    for q,w in product(M,repeat=2):
        s=add(q,mul(mul(q,w),add(I,q,-1)))
        check(mul(p,s)==mul(mul(p,q),add(I,mul(w,add(I,q,-1)))),"quotient defect")
        check(mul(add(s,I,-1),i)==mul(add(I,mul(q,w),-1),mul(add(q,I,-1),i)),"image defect")
        diff=add(s,w,-1)
        rhs=add(add(mul(add(q,I,-1),w),mul(add(I,q,-1),q)),mul(mul(q,add(I,w,-1)),q))
        check(diff==rhs,"successive difference")
        check(rk(diff)<=2*ip(q)+qp(w)+2*qp(q)+ip(w),"successive rank")
        check(rk(mul(q,w))<=int(any(map(any,mul(q,i))))+qp(w),"ambient rank")
        if ip(q)+qp(q)==0:
            check(mul(s,s)==s and not ip(s) and not qp(s),"prescribed summand")
        count+=1
        T=mul(q,w)
        a0=det(T)
        if a0:
            Q=add(T,I,-T[0][0]-T[1][1])
            left=scale(F(-1,a0),mul(Q,q))
            check(mul(left,w)==I and mul(w,left)==I,"transport inverse")
            inv+=1
    thickness=slices=0
    for prime,c,r,cstar,k in product((2,3,5,7),range(1,9),range(1,5),(4,9,16),range(9)):
        cp=r*c
        q=1
        while q*c<4*max(cp,cstar):
            q*=prime
        a=F(q*c,4)
        check(max(cp,cstar)<=a<prime*max(cp,cstar),"minimal power")
        x=F(k*c,16)
        check(x+(a/4+x)/q<=F(11*c,16),"guard thickness")
        thickness+=1
    for n in range(1,10):
        for seed in range(13):
            N=[[((seed+1)*(r+3)+s)%7-3 if s>r else 0 for s in range(n)] for r in range(n)]
            power=unit(n)
            S=scale(0,power)
            for _ in range(n):
                S=add(S,power)
                power=scale(-1,mul(power,N))
            check(not any(map(any,power)) and mul(S,add(unit(n),N))==unit(n)==mul(add(unit(n),N),S),"slice inverse")
            slices+=1
    print("762 summand corrections",count,"transport inverses",inv,"cutoffs",thickness,"triangular inverses",slices)


# Sections 19 and 20.1-2. Multiplier tails, rank factors, port prefixes and depth losses.
def horizons_762():
    # Evaluate exp(T) times the tail integral from T, by integration by parts.
    def moment(n,T):
        return 1 if n==0 else T**n+n*moment(n-1,T)
    tails=ranks=prefix=losses=0
    for num,den in product(range(1,82),range(1,7)):
        T=F(num,den)
        check(moment(2,T)-T*T*moment(0,T)==2*(T+1),"multiplier tail")
        check(F(6,100)*T*T/2==F(3,100)*T*T,"delay saving")
        tails+=1
    # Independent finite axes. Suppress the first b entries of each leaf;
    # compare the remaining tuples with the normalized product bound.
    for b,m in [(2,3),(3,4),(4,5),(4,6),(5,6)]:
        for n in range(1,7):
            left=sum(all(v>=b for v in x) for x in product(range(m),repeat=n-1))
            check(F(left,b**(n-1))==(F(m,b)-1)**(n-1)<=F(1,2**(n-1)),"rank projection")
            ranks+=1
    for size,d,h in product(range(1,9),range(1,17),range(1,10)):
        for exceptional in range(size):
            a=[-d]*size
            a[exceptional]=h+(size-1)*d
            bands=[range(-v,d) for v in a]
            check(sum(a)==h and sum(bool(x) for x in bands)==1,"pole total and empty bands")
            check(sum(map(len,bands))==h+size*d,"one band surjection length")
            prefix+=1
    scales=[F(1,4),F(1,2),F(1),F(3,2),F(4)]
    for k,i,cv in product(range(1,len(scales)+1),range(-37,38),range(1,9)):
        interval=scales[:k]
        boundary=min(v*i for v in interval)-cv
        j=boundary.numerator//boundary.denominator
        deficit=i-max(j/v for v in interval)
        K=max(1,(cv+1)/min(interval))
        check(deficit<=K and -max(deficit,0)/K>=-1,"signed depth support")
        losses+=1
    print("762 tail factors",tails,"rank products",ranks,"single bands",prefix,"depth bounds",losses)


# Sections 20.3-7. Depth grouping, clock carries, suffix losses and rank gain.
def clocks_762():
    def floor(x):
        return x.numerator//x.denominator
    groups=carries=reflections=0
    for i,j,Q,m in product(range(-21,22),range(-15,16),(1,2,3,5,11),(0,1,3,8)):
        penalty=max(0,i//Q-j//Q-m)
        exact=max(0,F(max(i-j,0),Q)-m)
        check(abs(penalty-exact)<1,"cost of coarse rounding")
        groups+=1
    for a,b,r in product(range(-23,24),range(-16,17),range(10)):
        scale=2**r
        x,y=F(a*scale,13),F(b*scale,15)
        u,v,z=map(floor,(x,y,x+y))
        check(z-u-v==((z%2-u%2-v%2)%2),"three-bit carry")
        carries+=1
        if x!=u:
            check(floor(-x)==-1-u and floor(-x)%2!=u%2,"reflected non-wall point")
            check(-F(u,scale)-F(floor(-x),scale)==F(1,scale),"reflected upper endpoint")
            reflections+=1
    paths=gain=0
    # Each interval is represented by the two endpoints after exponentiation.
    for edges in product(((F(1,4),F(1,2)),(F(2,3),F(3,2)),(F(2),F(3))),repeat=4):
        low=high=F(1)
        cost=F(0)
        for j,(a,b) in enumerate(edges):
            low*=a
            high*=b
            cost=cost*b+(j+1)
        suffix=F(1)
        direct=F(0)
        for j,(_,b) in reversed(list(enumerate(edges))):
            direct+=(j+1)*suffix
            suffix*=b
        check(direct==cost,"suffix endpoint loss")
        for i in range(-5,6):
            current=perturbed=F(i)
            for j,(a,b) in enumerate(edges):
                current=min(a*current,b*current)
                perturbed=min(a*perturbed,b*perturbed)-(j+1)
            check(current==min(low*i,high*i) and current-perturbed<=cost,"path support")
            paths+=1
    for X,Z,H,C,num in product(range(21),range(6),range(8),range(1,5),range(1,8)):
        eta=F(num,7)
        w=max(0,X+F(Z,4)-C*H)
        check(F(Z,4)<=w+C*H and -w<=-eta*X/(C+1)+eta*H,"depth gain")
        gain+=1
    print("762 groups",groups,"carries",carries,"reflections",reflections,"paths",paths,"gains",gain)


# Sections 21.1-2. Binary strips, collar and product errors, telescoping blocks.
def strips_762():
    c=F(1,32)
    sigma=c*c/32
    floors=outer=boxes=0
    for N in range(1,6):
        m=2*N+1
        for j in range(-12,21):
            z=F(j,8)
            a=(z+c)/4
            b=c*(1+c-z)/8
            q=[(a*(N-i)+b*i)/N for i in range(N)]+[b]*(N+1)
            check(len(q)==m and q[0]==a and q[N]==q[-1]==b,"affine interpolation")
            if 0<=z<=1:
                check(F(1,2)>a>=b>=4*sigma,"strip slopes")
                vals=[F(0)]
                for i,w in enumerate(q,1):
                    vals=[v+bit*w/2**i for v in vals for bit in (0,1)]
                check(vals[0]==0 and vals[-1]+sigma/2**m<=1,"unit strip")
                for t in range(1,2**m):
                    first=m-(t^(t-1)).bit_length()
                    diff=vals[t]-vals[t-1]
                    check(diff>=q[first]/2**m>sigma/2**m,"first different digit")
                floors+=len(vals)
            else:
                check(a*b<0,"opposite signs")
                i=min(range(N+1),key=lambda k:abs(q[k]))
                scale=(1+abs(z))/N
                check(abs(q[i])<=scale,"small common digit")
                span=sigma/2**m+sum(abs(q[k])/2**(k+1) for k in range(i,m))
                check(2**i*span<=3*scale,"common-prefix cover")
                outer+=1
    for i,j,k in product(range(1,8),repeat=3):
        h0,h1,ell=F(i-1,7),F(j,7),F(1,3*k)
        H=max(h0,h1)
        g=sigma*ell*H/3
        area=3*ell*(h0+h1)/2
        check(min(2*h0+h1,h0+2*h1)>=H,"middle third")
        check(area<=9*g/sigma and 0<(1-2*c)*g<=area,"gap decrement")
        check((1+2*c)*g<=2*(1-2*c)*g,"two collars")
    for k in range(1,6):
        for ts in product((F(1,4),F(1,3),F(3,4),F(1)),repeat=k):
            for eps in (F(1,3),F(1,8),F(1,19)):
                if prod(ts)<=eps/2:
                    continue
                eta=eps**3/(16*k)
                e=F(0)
                for t in reversed(ts[:-1]):
                    check(1+2*(1-t)<=t**-2,"complement")
                    e=2*eta+e/t**2
                check(e<=8*k*eta/eps**2==eps/2,"iterated strip error")
                boxes+=1
    # Test the sign and factor count in G_B P_i = G_(B+i) + D_(B+i).
    terms=0
    for n in range(1,9):
        for k in range(1,5):
            def expand(i,acc,factors,d):
                nonlocal terms
                if i==n:
                    check(factors<=F(n,k)+d+1,"closed factors")
                    terms+=1
                    return acc
                g=P[i]
                res=0
                for h in range(1,min(k,n-i)+1):
                    if h>1:
                        gnew=G(i,i+h)
                        res+=expand(i+h,acc*(g*P[i+h-1]-gnew),factors+1,d+1)
                        g=gnew
                    if h==k or i+h==n:
                        res+=expand(i+h,acc*g,factors+1,d)
                return res
            for P in product((0,1),repeat=n):
                def G(i,j):
                    return (i+sum(P[i:j])+2*j)%5-2
                before=terms
                check(expand(0,1,0,0)==prod(P),"product expansion")
                check(terms-before<=2**n,"number of terms")
    print(f"21.1-2 strip floors={floors}, outer spans={outer}, boxes={boxes}, block terms={terms}")


# Sections 21.5-8. Slot dimensions, branch projections, nested sums and steps.
def branches_762():
    slots=sectors=tails=grids=0
    for b,a,w in product((F(1),F(5,3)),(F(1,5),F(7,4)),range(-5,11)):
        sigma=prod(x/b for x in (F(1,2),F(2,7)))/b**2
        def dimension(x):
            return sigma*a*max(x,0)
        for p,g in product(range(4),range(5)):
            p,g=F(p,2),F(g,3)
            codim=dimension(w-p)-dimension(w-p-g)
            check(0<=codim<=sigma*a*g,"positive-part allowance")
            slots+=1
    for b in (F(2,3),F(3)):
        for n in range(1,6):
            for excess in product((F(0),F(1,6),F(1,3)),repeat=n):
                mass=[b*(1+e) for e in excess]
                rank=sum((-1)**sum(S)*prod(mass[j]/b for j in range(n) if not S[j])
                         for S in product((0,1),repeat=n))
                check(rank==prod(excess)<=F(1,3)**n,"removal inclusion-exclusion")
                sectors+=1
    for n,mstar in product(range(1,6),range(1,5)):
        C=F(4,3)
        weights=[F(1)]+[2*C/2**j for j in range(1,mstar+2)]
        terms=[(sum(v),prod(weights[j] for j in v),v.count(mstar+1))
               for v in product(range(mstar+2),repeat=n)]
        for h in range(0,n*(mstar+1)+1,2):
            tail=sum(w for d,w,r in terms if d>h)
            check(all(r*(mstar+1)<=h for d,w,r in terms if d<=h),"sparse factors")
            # 2^(-j/2) <= (5/7)^j, so the infinite geometric sum is at most 5/2.
            check(tail<=F(1,2**(h//2))*(1+5*C)**n,"nested weighted tail")
            tails+=1
    for k,shift in product(range(2,10),(F(0),F(2,5),F(1,2))):
        h=F(1,k)
        for cuts in ((F(-3,4),F(1,5),F(7,12)),(F(-3,10),F(-1,5),F(-1,6),F(1,2))):
            def value(x):
                return sum(x>=b for b in cuts)
            error=F(0)
            for i in range(-k-1,k+1):
                x=(i+shift)*h
                pts=sorted([x,x+h]+[c for c in cuts if x<c<x+h])
                error+=sum(t-s for s,t in zip(pts,pts[1:])
                           if value((s+t)/2)!=value(x+h/2))
            check(error<=2*(len(cuts)+1)*h,"midpoint table")
            grids+=1
    print(f"21.5-8 slot comparisons={slots}, branch sectors={sectors}, tails={tails}, grids={grids}")


# Section 22. Removal windows, root offsets and normalized time boxes.
def probes_762():
    windows=offsets=times=weights=0
    for T in (1000,1250,2019,4096,5000,11013):
        lo1,hi1=F(1,100)*T,F(3,100)*T
        lo2,hi2=F(8,100)*T,F(93,100)*T
        C=F(3,4)*(T+F(1,T))
        # Use only the mandated plateau and support bounds for the integrals.
        c1=C/(hi1-lo1-F(2,T))
        c2=C/(hi2-lo2-F(2,T))
        check(c1<40 and c2<F(9,10),"two removal windows")
        def lower_exp(x):
            return sum(x**i/factorial(i) for i in range(6))
        check(100/lower_exp(lo2)+c2<=F(95,100),"second path cover")
        check(c1/lower_exp(lo2)+c2<F(95,100),"endpoint path cover")
        check(F(85,1000)*T<=lo1+lo2-2<hi1+hi2+2<=F(965,1000)*T,"plateau")
        a,A=F(89,1000)*T,F(961,1000)*T
        check(10<a<lo1+lo2<hi1+hi2<A<T-20,"time support")
        check(F(2*T+1,3000)<=F(T,1000),"coarse partition")
        windows+=1
        for r,g in product((0,F(1,7),F(999,1000)),range(126)):
            x=(g+r)*F(8,100)*T
            if x>10*T:
                continue
            check(0<=x//(T*F(8,100))<=125 and x-g*F(8,100)*T<a,"switch group")
            offsets+=1
        for j,k,m in product(range(9),repeat=3):
            tf=2*T-F(j,32)
            star=tf+a+(A-a)*k/8
            ti=star+F(m*T,8)
            check(2*T+F(8,100)*T<=ti<=4*T,"entrance range")
            check(a<=ti-tf<=T+A,"sum of signed advances")
            check(2*T-1<=tf<=ti<=4*T,"probe domain")
            # A bin midpoint differs from the actual time by at most 0.0025.
            for dx in (F(-1,400),F(0),F(1,400)):
                p=round(ti+dx)-1
                q=-2*T-1
                d=p+q
                check(p<ti<p+2 and q<-tf<q+2,"extracted factors")
                check(F(8,100)*T-3<=d<=2*T-2 and d>=F(6,100)*T,"clock delay")
                check(F(8,100)*T-4<=d and d+4<=2*T+3,"Taylor weights")
                times+=1
    for d,e,h,K,r in product(range(13),range(14),(1,2,5,11),(1,3,5),(F(1,2),F(1,7),F(1,999))):
        H=max(d-r*e,F(0))/K
        check(min(-H/h,h-H)<=-max(H-h,0)<=-max(d-F(e,2)-K*h,F(0))/K,"depth displacement")
        weights+=1
    print(f"22 windows={windows}, grouped offsets={offsets}, probe times={times}, depth bounds={weights}")


# Section 23. Noncommuting leaf operators and disjoint root gaps.
def nonroots_762():
    collapses=nodes=choices=gaps=0
    # f_i is a column, H_k a row. H_k f_i = 1 for every i,k.
    def f(i):
        return (1,i,i*i,0)
    def H(k,x):
        return x[0]+(-1)**k*(k+2)*x[3]
    def update(x,i,c):
        return tuple(z+c*w for z,w in zip(x,f(i)))
    def term(out,x,g,h,a,b=None):
        v=H(a,x)-(0 if b is None else H(b,x))
        return update(update(out,h+1,v),g,-v)
    for length in range(1,25):
        for x in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(2,3,5,7)):
            y=x
            for k in range(1,length+1):
                y=update(y,k,-H(k-1,y))
            last=update(x,length,-H(length-1,x))
            z=last
            for k in range(1,length):
                z=term(z,x,k,k,k-1)
            check(y==z,"23.9 collapsed product")
            collapses+=1
            if length==1:
                continue
            # Telescope the row differences down a binary tree, including
            # non-singleton intervals with representatives at either endpoint.
            for side in (0,1):
                z=last
                stack=[(1,length-1,None)]
                while stack:
                    a,b,parent=stack.pop()
                    selected=(a,b)[side]-1
                    z=term(z,x,a,b,selected,parent)
                    nodes+=1
                    if a<b:
                        mid=(a+b)//2
                        stack.extend([(a,mid,selected),(mid+1,b,selected)])
                check(z==y,"dyadic sum over nonroot leaves")
    T=4000
    for n in range(2,12):
        for length in range(2,n+1):
            count=0
            for roots in combinations(range(n+1),length+1):
                # Strictly decreasing times fix a unique path order for each root set.
                s=sorted((F(i*T,1000*n) for i in roots),reverse=True)
                diffs=[s[k-2]-s[k-1] for k in range(2,length+1)]
                check(sum(diffs)<=F(T,1000) and min(diffs)>0,"disjoint gaps")
                d=[F(1,T**2)+t/T for t in diffs]
                check(prod(d)<=(F(1,T**2)+F(1,1000*(length-1)))**(length-1),"AM-GM")
                count+=1
                gaps+=len(diffs)
            check(count==comb(n+1,length+1),"root-set factor")
            choices+=count
    print(f"23 products={collapses}, tree nodes={nodes}, root sets={choices}, gaps={gaps}")


# Section 24. Defect of activation, exact projection, clocks, Taylor filter.
def transfer_762():
    dims=maps=clocks=filters=0
    for n,m,e,b in product(range(1,14),(F(3,2),F(5,3),F(7,4)),(F(1,13),F(1,89)),(F(1),F(2,3))):
        gap=((m+e)/b)**(n-1)-(m/b)**(n-1)
        check(gap==0 if n==1 else 0<gap<=(n-1)*e/b*((m+e)/b)**(n-2),"cokernel rank")
        dims+=1
    for p,q,t0 in product(range(-2,3),repeat=3):
        # E_r -> E -> B is a split flag of dimensions 1, 2, 3.
        def R(v):
            x,y=v
            return (x+y,y,x-y)
        def h(v):
            a,b,c=v
            u=a-2*b-c
            return (a-b+p*u,b+q*u)
        def t(v):
            a,b,c=v
            return c+(t0+1)*b
        def J(v):
            a,b,c=R((t(v),0))
            x,y=h(v)
            u,w,z=R((x-t(R((x,y))),y))
            return (a+u,b+w,c+z)
        for x,y in product(range(-1,2),repeat=2):
            check(h(R((x,y)))==(x,y) and t(R((x,0)))==x,"left inverse")
            check(J(R((x,y)))==R((x,y)),"JR=R")
        for v in ((1,0,0),(0,1,0),(0,0,1)):
            check(J(J(v))==J(v) and R(h(J(v)))==J(v),"relation projector")
            maps+=1
    for real,offset,r,s in product(range(-6,7),range(7,15),range(9),range(9)):
        x,y=F(r,4),F(s,4)
        endpoint=offset+(4 if real<0 else 0)
        a=x-(2 if real<0 else 0)
        b=y-(2 if real<0 else 0)
        check(endpoint+a+b==offset+x+y and max(-real*a,-real*b)<=0,"normalized clock signs")
        clocks+=1
    for l,j,q in product(range(1,17),range(2,10),range(1,5)):
        n=j*(l+1)
        # Summing N-th roots for a monomial selects exactly the class l mod N.
        ords=[s for s in range(l+q*n+1) if (s-l)%n==0]
        check(ords==[l+i*n for i in range(q+1)],"selected Taylor orders")
        check(2*sum(l<=k for k in range(1,q*n+1))>=q*n,"small factors")
        ratio=F(l**(q*n)*factorial(l),factorial(l+q*n))
        check(ratio**2<=F(1,2**(q*n)),"factorial tail")
        filters+=1
    print(f"24 defects={dims}, projector columns={maps}, clock signs={clocks}, Taylor tails={filters}")


# Section 25. Weighted depth bounds, the rectangle, disk radii, and signs.
def determinant_762():
    gauges=rectangles=targets=signs=disks=0
    def positive(x):
        return max(F(0),x)
    for k,m,i,j in product((1,2,5,8),(F(0),F(5,4),F(2)),range(32),range(32)):
        u,v=(positive(F(r,k)-2*m) for r in (i,j))
        block=-positive(F(2*i-j,2*k)-m)
        check(block<=-positive(u-v/2),"translated depth term")
        check(block+(u-v)/2<=-(u+v)/6,"conjugated depth bound")
        check(i+j<=k*(4*m+u+v),"index sum")
        gauges+=1
    for k,m,t,z,p in product((1,2,7),(F(0),F(3,2)),range(4),range(-5,6),(F(0),F(5,7),F(9,2))):
        lam=2+t+positive(z)+p
        cut=ceil(k*(2*m+12*lam))
        for i,j in product((0,cut-1,cut,cut+1),repeat=2):
            u,v=(positive(F(r,k)-2*m) for r in (i,j))
            bound=t+z+p-(u+v)/12
            check(bound<=lam and (max(i,j)<=cut or bound<0),"rectangle excess")
            rectangles+=1
    total=F(0)
    for j in range(90):
        mass=F(j+1,(2+j)**5)
        check(mass<F(1,1+j)-F(1,2+j),"telescoping majorant")
        total+=mass
        check(total<1-F(1,j+2),"target sum")
        targets+=1
    # Finite sums of one-step cochain complexes. The kernel is zero.
    for lengths in product(range(4),repeat=6):
        dims=(0,0)+lengths
        curvature=sum((-1)**(n+1)*value for n,value in enumerate(lengths,1))
        euler=sum((-1)**j*value for j,value in enumerate(dims))
        check(curvature==euler,"cokernel in degree n+1")
        signs+=1
    for u,y in product(range(1,65),range(-8,9)):
        t=h=F(u,2)
        check((t+h,h/2)==(u,F(u,4)),"mean disk")
        # D(iy,u) is in D(iy+u,2u) by the triangle inequality.
        for a,b in ((3,4),(-4,3),(-3,-4),(5,0),(0,0)):
            x,v=F(a*u,5),y+F(b*u,5)
            check(x*x+(v-y)**2<=u**2 and (x-u)**2+(v-y)**2<=(2*u)**2,"curvature disk")
        disks+=1
    print(f"25 gauges={gauges}, rectangle samples={rectangles}, target sums={targets}, signs={signs}, disks={disks}")


# Sections 26-27. A support identity, digit labels, and both cutoff choices.
def legs_762():
    check(6**2==(-4)**3-25*(-4),"auxiliary curve point (not its height)")
    kernels=labels=cuts=aligned=two=0
    # Two integral rows with an explicit left combination. Use finite quotients only.
    for p,k,m in product((2,3,5),range(3),range(1,5)):
        a,b=p**k*2,p**k*3
        check(-a+b==p**k,"left combination")
        for x in range(p**m):
            if (a*x)%(p**m)==(b*x)%(p**m)==0:
                check((p**k*x)%(p**m)==0,"common kernel")
                kernels+=1
    for k,n in product(range(2,9),range(1,6)):
        sums=set()
        for digits in product(range(k),repeat=n):
            x=sum(v*k**i for i,v in enumerate(digits))
            check(tuple(x//(k**i)%k for i in range(n))==digits,"base k expansion")
            sums.add(x)
            labels+=1
        check(sums==set(range(k**n)),"finite label ball")
        b=(k**n).bit_length()-1
        check(2**b<=k**n<2**(b+1),"successive powers of two")
    for lam,ratio,a in product((F(1,4),F(2,5),F(9,10)),(F(1),F(201,200),F(1009,1000)),(120,240)):
        mu=lam*ratio
        a1,b1=F(a),F(13*a,10)
        a2,b2=F(21,20)*lam*a,F(6,5)*lam*a
        check(mu<=1 and mu*a1<a2<b2<lam*b1 and b2-a2==F(3,20)*lam*a,"interval legs")
        for c2 in (mu*b1,lam*b1):
            check(b2<=c2<2*a2 and b1<2*a1,"cutoffs")
            cuts+=1
            for p,z,theta,h in product((2,3,5),range(-3,4),(lam,(lam+mu)/2,mu),range(10)):
                f=F(p)**z
                s=(a2+(b2-a2)*F(h,10))/f
                check(f*s<c2<p*f*s and (f/p)*s<a2 and (p*f)*s>=b2,"single target frequency")
                x=f*s/theta
                check(a1<x<b1 and x<b1<p*x,"source interval and frequency")
                if p==2:
                    two+=1
                aligned+=1
    print(f"26-27 kernel samples={kernels}, digit tuples={labels}, cutoffs={cuts}, aligned={aligned}, p=2 cases={two}")


# Section 28. Length loss, congruence precision, geometric sums and integral charts.
def charts_762():
    steps=precision=series=sets=rows=0
    for k,n,d,c in product(range(1,9),range(1,80),range(1,5),(0,1,3)):
        j=n//3
        excess=max(0,d*(j-c))
        # Round the number of trials upward. Test the resulting bound by integers.
        count=ceil(2*k*log(n+2))
        check(excess*(k-1)**count*(n+2)**2<=d*j*k**count,"positive length excess")
        steps+=1
    for k,n in product(range(8),range(1,17)):
        if n<k:
            continue
        m=n
        for _ in range(9):
            check(3*m-k>=2*m,"precision at the next step")
            m*=2
            precision+=1
    for b,eta in product(range(1,15),(F(1,5),F(1,3),F(9,2))):
        M=int(b/eta)+2
        for i in range(1,20):
            check(F(b*sum(M**j for j in range(i)),M**i)<F(b,M-1)<eta,"separated discrepancies")
            series+=1
    for q in (2,3,5,7,11,13):
        for d in (1,2,3):
            points=list(product(range(-(q//3),q//3+1),repeat=d))
            check(len({tuple(x%q for x in v) for v in points})==len(points),"small integral balls")
            sets+=1
            for coeff in range(1,q):
                row=(coeff,)+tuple((coeff+j)%q for j in range(1,d))
                zero=sum(sum(a*b for a,b in zip(row,v))%q==0 for v in product(range(q),repeat=d))
                check(zero==q**(d-1),"one primitive row")
                rows+=1
        bound=-F(1,q-1)
        for v in range(-10,11):
            check((v>bound)==(v>=0),"strict valuation threshold")
        check((-1>=bound)==(q==2),"strictness at two")
    print(f"28 excess={steps}, precisions={precision}, sums={series}, balls={sets}, rows={rows}, valuation primes=6")


# Section 29. Projected labels, exact counts, signs and the example over Q(i).
def projected_762():
    labels=volumes=norms=0
    check({2*x+3*y for x,y in product((0,1),repeat=2)}=={0,2,3,5},"unit projection")
    for a,b in product(range(1,8),repeat=2):
        if gcd(a,b)!=1:
            continue
        alphabet={0,a,b,a+b}
        partial={0}
        for n in range(1,21):
            partial={u+v for u in partial for v in alphabet}
            direct={a*i+b*j for i,j in product(range(n+1),repeat=2)}
            check(partial==direct,"n-fold sum and box image")
            labels+=1
            if (a,b)==(2,3):
                check(partial==set(range(5*n+1))-{1,5*n-1},"two gaps including radius one")
            if n>=max(a,b):
                # Each fiber is a chain of steps (b,-a) inside the square.
                starts={(i,j) for i,j in product(range(n+1),repeat=2) if i<b or j+a>n}
                check(len(partial)==len(starts)==(a+b)*(n+1)-a*b,"leading coefficient")
                volumes+=1
    def mul(z,w):
        a,b=z
        c,d=w
        return a*c-b*d,a*d+b*c
    def conj(z):
        return z[0],-z[1]
    for z in product(range(-6,7),repeat=2):
        check(mul(z,conj(z))==(z[0]**2+z[1]**2,0),"circle norm")
        check(conj(mul(z,(0,-1)))==mul(conj(z),(0,1)),"conjugation of 1/i")
        norms+=1
    x=-4
    y=(6,0)
    Y=mul((0,1),y)
    X=-x
    check(Y==(0,6) and conj(Y)==(0,-6) and mul(Y,Y)==(X**3-25*X,0),"quadratic example")
    print(f"29 label sums={labels}, eventual counts={volumes}, conjugations={norms}, radii=1..20, unit letters=0,2,3,5")


# Section 30.1. Truncated jets, half-open intervals, signed shifts and the orientation.
def jet_action_762():
    # Q^2 model for Q(i), f=X^2+1, v=-X/2 and P=(3X+X^3)/2.
    def mul(x,y):
        a,b=x
        c,d=y
        return (a*c-b*d,a*d+b*c)
    def conv(x,y):
        z=[]
        for j in range(len(x)):
            u=[mul(x[k],y[j-k]) for k in range(j+1)]
            z.append(tuple(map(sum,zip(*u))))
        return z
    def order(x):
        return next((j for j,t in enumerate(x) if t!=(0,0)),len(x))
    jets=half=shifts=betti=0
    for tau,r,sign in product(range(1,17),range(1,5),(-1,1)):
        t=[(0,sign)]+[(0,0)]*(tau-1)
        x=[t[j] if j<r else (F(1,j),F(sign,j+1)) for j in range(tau)]
        for i in range((tau-1).bit_length()):
            cube=conv(conv(x,x),x)
            x=[tuple(F(3*a+b,2) for a,b in zip(p,q)) for p,q in zip(x,cube)]
            err=[tuple(a-b for a,b in zip(p,q)) for p,q in zip(x,t)]
            check(order(err)>=min(tau,r*2**(i+1)),"doubling in truncated ring")
            jets+=1
        check(x==t,"exact scalar on all layers")
    for p,n,d in product((2,3,5,7,11,13),range(1,18),range(1,12)):
        a=F(n,d)
        for m in range(1,16):
            s=F(1,p)+F(m,15)*(1-F(1,p))
            hits=sum(a<=s*F(p)**k<2*a for k in range(-6,11))
            check(hits<=1 and (p!=2 or hits==1),"half-open interval")
            half+=1
    for n,d,k in product(range(1,8),range(3,12),range(1,8)):
        a=F(n,3)
        delta=F(1,d)
        h=delta*a/2
        lo=a+k*h
        for u,v in product((0,F(1,2),1),repeat=2):
            beta=lo+a+u*(h+a)
            prime=lo+h*v
            check(beta-prime>=(1-delta/2)*a,"shift difference")
            check(-k*(beta-prime)<=-k*(1-delta/2)*a,"negative local logarithm")
            shifts+=1
    for s,t in product(range(-12,13),repeat=2):
        z=(s,t)
        check(mul((0,1),z)==(-t,s) and mul((0,1),(-t,s))==(-s,-t),"orientation")
        betti+=1
    check([i for i in range(5) if (i*i+1)%5==0]==[2,3],"split prime")
    print(f"30.1 jet iterations={jets}, intervals={half}, shifts={shifts}, rotations={betti}, roots mod 5=2,3")


# Sections 30.2-30.7. Rounding, frame powers, noncommuting masks and division labels.
def bridge_masks_762():
    # Lemma 30.11 over Q, C=1/2, t=2, R=3/2, N divisible by 2D^2.
    rounded=0
    for d,v in product(range(1,5),range(-4,5)):
        N=2*d*d*2
        beta=F(v,d)
        def shift(k):
            return [comb(k,j)*(-beta)**(k-j) for j in range(k+1)]
        coeff=shift(N)
        check(all(q.denominator==1 for q in coeff[-3:]),"leading integral terms")
        loss=F(0)
        for j in range(3,N+1):
            k=N-j
            a=round(coeff[k])-coeff[k]
            check(abs(a)<=F(1,2),"covering radius")
            for i,b in enumerate(shift(k)):
                coeff[i]+=a*b
            loss+=abs(a)*F(2,3)**j
        check(loss<1 and all(q.denominator==1 for q in coeff) and coeff[-1]==1,"monic corrections")
        rounded+=1
    e=[0,1]
    for m in range(1,100):
        e.append(2*e[-1]-e[-2]+2)
        check(e[-1]==(m+1)**2,"cone degree")
    # All matrices are 3 by 3 over Z. Projectors commute within a table only.
    I=tuple(int(i==j) for i in range(3) for j in range(3))
    def unit(i,j):
        return tuple(int(k==3*i+j) for k in range(9))
    def add(*xs):
        return tuple(map(sum,zip(*xs)))
    def mul(*xs):
        A=I
        for B in xs:
            A=tuple(sum(A[3*i+k]*B[3*k+j] for k in range(3))
                    for i in range(3) for j in range(3))
        return A
    def scale(c,A):
        return tuple(c*x for x in A)
    def sub(A,B):
        return add(A,scale(-1,B))
    diag=[unit(k,k) for k in range(3)]
    C=[diag[1],add(diag[0],diag[2])]
    def table(U,V):
        check(mul(U,V)==I and mul(V,U)==I,"table basis")
        t=[mul(U,E,V) for E in diag]
        check(add(*t)==I and all(mul(a,b)==scale(int(i==j),a)
                                  for i,a in enumerate(t) for j,b in enumerate(t)),"table")
        return t
    tests=bad_order=0
    for k in (-3,-1,1,2):
        A=[]
        for a in (0,1):
            S=scale(k,unit(1-a,2))
            full=table(add(I,S),sub(I,S))
            check(mul(full[a],C[a])==(0,)*9,"omitted points")
            A.append([P for j,P in enumerate(full) if j!=a])
        S=scale(k,unit(0,1))
        T=unit(1,2)
        U=unit(2,0)
        B=table(mul(add(I,S),add(I,T),add(I,U)),mul(sub(I,U),sub(I,T),sub(I,S)))
        check(add(*(mul(i,j,C[a]) for a in (0,1) for i in A[a] for j in B))==I,"bridge")
        for a in (0,1):
            for bits in product((0,1),repeat=5):
                def left(swap):
                    return add(*(scale(bits[2+j]-bits[i],mul(Y,X,C[a]) if swap else mul(X,Y,C[a]))
                                 for i,X in enumerate(A[a]) for j,Y in enumerate(B)))
                Ad=add(*(scale(bits[i],X) for i,X in enumerate(A[a])))
                Bd=add(*(scale(bits[2+j],Y) for j,Y in enumerate(B)))
                rhs=mul(add(*A[a]),sub(Bd,Ad),add(*B),C[a])
                check(left(False)==rhs,"bits in the specified order")
                bad_order+=left(True)!=rhs
                tests+=1
    check(bad_order>0,"order-sensitive examples")
    labels=same=reductions=0
    # R/Z, period 1. Lifts i/n, (v/s+j)/n. The shift per patch is a multiple of s.
    for n in range(2,19):
        for s in range(1,n+1):
            if n%s:
                continue
            for q in (1,2,5):
                for i,j in product(range(n),repeat=2):
                    v=(i+2*j+1)%s
                    a=F(i,n)
                    b=(F(v,s)+j)/n
                    raw=v+s*(j-i)
                    check(s*(b-a)==F(raw,n),"lifted path difference")
                    u=v+s*(j%q-i%q)
                    check((u-v)%s==0,"congruence across patches")
                    if i//q==j//q:
                        check(u==raw,"unchanged inside a patch")
                        same+=1
                    for m in range(2,n+1):
                        if n%m==0:
                            check(((n//m)*(s*(b-a))-F(raw%m,m))%1==0,"division transition")
                            reductions+=1
                    labels+=1
    print(f"30.2-30.7 rounded={rounded}, degrees={len(e)-2}, mask colors={tests}, swapped failures={bad_order}, pairs={labels}, same patch={same}, reductions={reductions}")


# Section 31. First-order correction, geometric sums and products in column order.
def corrections_762():
    from itertools import permutations
    jets=corrections=adjugates=opposite=0
    # Algebraic identities only. R=Q[z,t]/(z^m-1,t^2), eta=z(1+t/m).
    for m in (2,3,4,5,7,8,9,11,13,16,25,27,32,49,64,81):
        def term(j,k,c=1):
            return {(j%m,k):F(c)}
        def plus(*terms):
            out={}
            for a in terms:
                for x,c in a.items():
                    out[x]=out.get(x,0)+c
            return {x:c for x,c in out.items() if c}
        def times(a,b):
            return plus(*(term(i+j,h+k,c*d) for (i,h),c in a.items()
                          for (j,k),d in b.items() if h+k<=1))
        def power(a):
            ans=term(0,0)
            for _ in range(m):
                ans=times(ans,a)
            return ans
        one=term(0,0)
        t=term(0,1)
        eta=plus(term(1,0),term(1,1,F(1,m)))
        root=times(eta,plus(one,term(0,1,F(-1,m))))
        check(power(eta)==plus(one,t) and root==term(1,0) and power(root)==one,"first jet")
        main=plus(times(term(0,0,m),eta),term(0,0,-m))
        canon=plus(times(term(0,0,m),root),term(0,0,-m))
        corrected=plus(main,term(0,1,-1))
        check(plus(canon,term(1,1))==main,"canonical displacement")
        check(plus(corrected,times(term(0,0,-1),canon))==plus(term(1,1),term(0,1,-1)),"sign")
        jets+=1

    def eye(n):
        return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
    def prod(A,B):
        cols=tuple(zip(*B))
        return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in cols) for row in A)
    def total(*matrices):
        return tuple(tuple(map(sum,zip(*rows))) for rows in zip(*matrices))
    def times_int(A,c):
        return tuple(tuple(c*x for x in row) for row in A)
    def tensor(A,B):
        return tuple(tuple(a*b for a in row for b in r) for row in A for r in B)
    I2=eye(2)
    for p,h,k in product((2,3,5,7),(1,2,3),range(1,10)):
        M=times_int(((1,2),(3,-1)),p**h)
        C=total(I2,times_int(M,-1))
        S=I2
        X=I2
        for _ in range(1,(k+h-1)//h):
            X=prod(M,X)
            S=total(S,X)
        check(prod(S,C)==prod(C,S),"two sides")
        check(all((a-b)%p**k==0 for r,s in zip(prod(S,C),I2) for a,b in zip(r,s)),"finite series")
        corrections+=1

    for d in range(4):
        I=eye(2**d)
        zero=times_int(I,0)
        def entry(i,j):
            T=eye(1)
            A=((i+1,1+j),(1-i,2*i+j))
            for h in range(d):
                T=tensor(T,A if j==h else I2)
            return T
        Y=[[entry(i,j) for j in range(d)] for i in range(d)]
        def minor(R,C):
            terms=[]
            for perm in permutations(R):
                inv=sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
                out=I
                for row,col in zip(perm,C):
                    out=prod(out,Y[row][col])
                terms.append(times_int(out,(-1)**inv))
            return total(*terms)
        D=minor(range(d),range(d))
        if d==0:
            check(D==I,"empty determinant")
            continue
        if d>=2:
            check(prod(Y[0][0],Y[1][0])!=prod(Y[1][0],Y[0][0]),"noncommuting entries in a column")
        skip=lambda i:[a for a in range(d) if a!=i]
        adj=[[times_int(minor(skip(j),skip(i)),(-1)**(i+j)) for j in range(d)] for i in range(d)]
        for i,j in product(range(d),repeat=2):
            target=D if i==j else zero
            check(total(*(prod(Y[i][k],adj[k][j]) for k in range(d)))==target,"Y adj Y")
            opposite+=total(*(prod(adj[i][k],Y[k][j]) for k in range(d)))!=target
            adjugates+=1
    check(opposite>0,"side-sensitive control")
    print(f"31 lifts={jets}, finite sums={corrections}, adjugate entries={adjugates}, reversed failures={opposite}, empty determinant=1")


# Sections 32-33. Determinant factors, the norm-one circle and signed exponents.
def volumes_762():
    def det(a):
        M=[list(map(F,row)) for row in a]
        d=F(1)
        for i in range(len(M)):
            k=next((j for j in range(i,len(M)) if M[j][i]),None)
            if k is None:
                return F(0)
            if k!=i:
                M[k],M[i]=M[i],M[k]
                d=-d
            v=M[i][i]
            d*=v
            for j in range(i+1,len(M)):
                c=M[j][i]/v
                M[j]=[x-c*y for x,y in zip(M[j],M[i])]
        return d
    blocks=circles=local=signs=0
    for g,r,m,k in product((1,2,3),range(5),(2,4,6,8),(1,2,4)):
        periods=[[F((i+3)*(j+3)+(i==j),i+1) for j in range(g)] for i in range(g)]
        reg=[[F(1,i+j+1) for j in range(r)] for i in range(r)]
        full=[row+[F(i-j,1+j) for j in range(r)] for i,row in enumerate(periods)]
        full.extend([[F(0)]*g+[-2*m*x for x in row] for row in reg])
        # Undo the shear with arbitrary integral coefficients.
        before=[row[:] for row in full]
        for i in range(r):
            for j in range(g):
                before[g+i]=[a-(i+j+1)*b for a,b in zip(before[g+i],before[j])]
        expected=(-2*m)**r*det(periods)*det(reg)
        check(det(before)==det(full)==expected and expected,"block determinant")
        check(abs(expected)*F(k,(2*m)**r)==k*abs(det(periods))*det(reg),"height cancellation")
        blocks+=1
    primes=(2,3,5,7,11,13,17,19)
    def val(n,l):
        v=0
        while n%l==0:
            n//=l
            v+=1
        return v
    for flags in product((0,1),repeat=len(primes)):
        S=[p for p,f in zip(primes,flags) if f]
        chi=lambda p:0 if p==2 else 1 if p%4==1 else -1
        factor=prod((F(p-chi(p),p) for p in S),start=F(1))
        ratio=F(1,8)*factor
        exps={l:-3*(l==2)+sum(val(p-chi(p),l)-val(p,l) for p in S) for l in primes}
        c=prod(F(l)**(-e) for l,e in exps.items())
        check(c*ratio==1,"infinite normalization")
        for l,e in exps.items():
            check(val(c.numerator,l)-val(c.denominator,l)==-e,"opposite valuations")
            local+=1
        for r in range(4):
            omitted=prod((1-F(1,p) for p in S),start=F(1))
            D=F(7,3)
            B=F(11,5)
            check(B*D*omitted**r/(D*omitted**r)==B,"diagram at zero")
        circles+=1
    # Formal rational substitutes for period ratios; no test of transcendence.
    for b in product(range(4),repeat=4):
        for eps in product((1,-1),repeat=2):
            q=(F(2),F(2)**eps[0],F(3),F(3)**eps[1])
            a=b[0]+eps[0]*b[1]
            c=b[2]+eps[1]*b[3]
            check(prod(x**d for x,d in zip(q,b))==F(2)**a*F(3)**c,"signed class count")
            signs+=1
    print(f"32-33 volume blocks={blocks}, circle sets={circles}, local exponents={local}, signed monomials={signs}")


# Sections 34-36. Span, translated Taylor coefficients and depth thresholds.
def translated_charts_762():
    def det(a,b):
        return a[0]*b[1]-a[1]*b[0]
    lines=[(0,1)]+[(1,k) for k in range(-4,5)]
    spans=coeffs=tails=depths=0
    for a,b,c in product(lines,repeat=3):
        if not det(a,b) or not det(a,c) or not det(b,c):
            continue
        # Intersections with c vanish, but projection to R^2/c still spans.
        x,y=F(det(c,b),det(a,b)),F(det(a,c),det(a,b))
        check(tuple(x*i+y*j for i,j in zip(a,b))==c,"span before intersection")
        check(det(c,a)*det(c,b)!=0 and x*det(c,a)+y*det(c,b)==0,"quotient")
        spans+=1
    for x,s,d,k in product((F(-5,3),F(0),F(1,4),F(2)),(F(-1),F(0),F(3,2)),range(9),range(7)):
        lhs=sum(comb(n,k)*x**(n-k)*(-s)**n/factorial(n) for n in range(k,d+k+1))
        q=sum((-s*x)**j/factorial(j) for j in range(d+1))
        check(lhs==(-s)**k*q/factorial(k),"Taylor translation")
        coeffs+=1
    # Enclose e by a factorial sum and its geometric remainder bound.
    lo=sum(F(1,factorial(j)) for j in range(14))
    hi=lo+F(15,14*factorial(14))
    for T,X,N in product((1,2,7),(F(0),F(1,3),F(1),F(5,2)),(1,2,3,8)):
        d=ceil(2*lo*T*X+2*(N+1))
        check(d==ceil(2*hi*T*X+2*(N+1)),"degree")
        j=d+1
        term=(T*X)**j/factorial(j)
        ratio=T*X/(j+1)
        check(term<=F(1,2**j) and ratio<=F(1,2),"first omitted term")
        check(term/(1-ratio)<=F(1,2**d) and hi**N<=2**d,"tail and precision")
        tails+=1
    for u,h,K,r in product((F(1,2),F(2,3),F(4,5)),range(5),(1,3,5),(2,3,7)):
        # u=exp(-a), choose delta strictly inside the allowable interval.
        delta=(1-u)/(K*r)
        D=ceil((1+(1+u)*h+K)/(1-u-K*delta))
        for t in (D-1,D,D+1,2*D):
            check(((1-u)*t-1-(1+u)*h>=K*(delta*t+1))==(t>=D),"depth threshold")
            depths+=1
    print(f"34-36 distinct line triples={spans}, Taylor identities={coeffs}, tails={tails}, depth tests={depths}")


# Sections 37-38. Translated charts, truncated depth estimates and Jensen disks.
def disk_estimates_762():
    import cmath
    def phi(t):
        return t-1+cmath.sqrt(1+t)-sqrt(2)
    chart=strip=clip=disks=tuples=0
    for a,b,u,v in product((-18,-3.5,0,2,2.25,10),(-7.5,-1,0,0.5,20.25),(0.01,1,3.25,20),(-40,-2,0,3,100)):
        x=complex(a,b)
        h=complex(-max(0,ceil(2-a)),round(b))
        t=complex(u,v)
        d=(x-h).real
        r=0.5+d/abs(cmath.sqrt(1+t)+cmath.sqrt(1+t+d))
        check(d>=2 and abs(x+phi(t)-h-phi(t+d))<=r+1e-11,"chart discrepancy")
        check(r<0.5+d/2<(t+d).real-0.5,"strict chart inclusion")
        chart+=1
    for H,w,z in product((1,2,9,16,64,10000),(0,0.125,1,35),(-1,-0.75,0,0.5,1)):
        b=10*(1+sqrt(H))+w
        t=complex(b,z*H)
        check(abs(phi(t)-t)<=3+sqrt(1+b+H)<b-0.5,"half strip")
        strip+=1
    for d,h,M in product(range(41),range(81),(1,2,5,14,41,80,100)):
        change=min(d,M)-min(h,M)
        if h<2*d:
            check(change<=d,"forward loss")
        else:
            check(change<=0 and (h>M or 2*change<=-h),"forward gain")
        if 1+d+h<=M:
            check(change==d-h,"unclipped")
        clip+=1
    for s,m in product((1,2),range(30)):
        count=sum(1 for _ in product(range(m+1),repeat=s))
        check(count==(m+1)**s and count*(m+1)==(m+1)**(s+1),"rank times cost")
        tuples+=1
    for R,Y,B,y in product((32,64.125,101,500.25),(-7.5,-1,0,12.25),(10,13,44),(-1,0,1)):
        x=complex(-ceil(4*R),round(Y))
        check(abs(x+phi(4*R)-1j*Y)+R<3*R/2<4*R-0.5,"large disk")
        check(abs(4*R-complex(B*R,y))+3*R/2<=(B-2)*R,"Jensen subdisk")
        check(F(B-1,B-2)>1 and B*R-(B-1)*R==R,"positive kernel and center")
        disks+=1
    print(f"37-38 chart samples={chart}, strips={strip}, clipped depths={clip}, ranks={tuples}, Jensen disks={disks}")


# Sections 39-40. Product zeros, chord counts, repeated samples and tents.
def zeros_and_chords_762():
    import cmath
    from statistics import median
    roots=[]
    for m,n,s in product(range(5,27),range(-1,2),(-1,1)):
        theta=acos(exp(-m/2)/2)
        z=complex(-m/2,2*pi*n+s*theta)
        u=cmath.exp(-z)
        check(abs(1+exp(-m)*(u*u-u))<1e-13 and abs(2*u-1)>1,"simple zero")
        roots.append((z,m,n,s))
    inside=[(z,m,n,s) for z,m,n,s in roots if abs(z)<=10]
    ends=[max(m for z,m,n,s in inside if (n,s)==r) for r in ((1,1),(1,-1),(0,1))]
    check(len(roots)==132 and len(inside)==72 and ends==[12,17,19],"Figure 6")
    check(all(abs(z-30)>10 for z,m,n,s in roots),"moving disk")
    chord=tests=spikes=0
    for lo,d,shift in product(range(-6,7),range(0,28),range(-8,9)):
        a,b=F(lo,5),F(lo,5)+F(d,4)
        y=F(shift,8)
        hits=sum(a<=y+n<=b for n in range(-4,12))
        check(abs(hits-(b-a))<=1,"closed chord error")
        check(sum(a<y+n<=a+1 for n in range(-4,5))==1,"half-open period")
        chord+=1
    for b in (5,7,9):
        for multiplicity in range(5):
            for flags in product((0,1),repeat=b):
                if all(flags):
                    continue
                w=[2*multiplicity+2*(i+1)*f for i,f in enumerate(flags)]
                check(min(w)==2*multiplicity,"minimum with a clean sample")
                if 2*sum(flags)<b:
                    noisy=[(-1000 if i%2 else 1000) if f else x+F((i%3)-1,2)
                           for i,(x,f) in enumerate(zip(w,flags))]
                    check(round(median(noisy)/2)==multiplicity,"strict majority")
                    spikes+=1
                tests+=1
    def tent(t):
        return max(F(0),min(1+3*t,1-2*t))
    samples=[F(i,20) for i in range(-9,15)]
    for x,y in product(samples,repeat=2):
        check(abs(tent(x)-tent(y))<=3*abs(x-y),"tent slope bound")
        check((tent(x)>=F(1,2))==(-F(1,6)<=x<=F(1,4)),"tall interval")
    print(f"39-40 dots={len(roots)}, left={len(inside)}, right=0, last indices={ends}, chords={chord}, minima={tests}, medians={spikes}, tent pairs={len(samples)**2}")


# Sections 41-43 and Part VIII opening. Canonical factors, phase, moments, twists.
def central_and_phase_762():
    import cmath
    factors=kernels=moments=0
    for lam,j,k in product((-4,-2,-1,F(1,3),F(1,2)),range(-9,10),range(10)):
        z=F(j,7)
        if z==lam:
            continue
        b=1/(z-lam)+sum(z**(s-1)/F(lam)**s for s in range(1,k+1))
        check(b==(z/lam)**k/(z-lam),"logarithmic derivative of E_k")
        check(abs(1/lam**2+1/(1j*float(lam))**2)<1e-13,"paired zeros")
        factors+=1
    for H,lam in product(range(3,25),[F(i,4) for i in range(-23,3) if i]):
        m=H//3
        w=H/(H-lam)
        dlog=1/(w-1)+sum(w**j for j in range(m))
        check(dlog*H/(H-lam)**2==w**(m+1)/lam,"kernel derivative")
        kernels+=1
    for b,turns in product(range(-6,7),range(-3,4)):
        check(abs(cmath.exp(1j*pi*b*(1+2*turns))-(-1)**b)<5e-14,"signed orders")
    for a,turns in product([F(1,j) for j in range(3,12)],range(-4,5)):
        u=sqrt(a)
        # Continue the square root by the principal root of each small ratio.
        n=128
        delta=pi*(1+2*turns)/n
        for j in range(n):
            u*=cmath.sqrt(cmath.exp(1j*(j+1)*delta)/cmath.exp(1j*j*delta))
        check(abs(u-1j*sqrt(a)*(-1)**turns)<1e-13,"upper bypass and extra turns")
    for h,t,m in [(1,2,3),(2,2,inf),(-1,1,3),(-2,1,inf),(F(1,2),1,1),(0,inf,inf)]:
        orders=[(i+1,h*b) for i,b in enumerate((F(1),F(-1),F(1,2)))]
        check(min((r for r,s in orders if s<0 or s.denominator!=1),default=inf)==t,
              "power series radius")
        check(min((r for r,s in orders if s.denominator!=1),default=inf)==m,
              "single-valued meromorphic radius")
    for a in (F(1),F(2),F(7,2)):
        poles=[(0,2),(-1,-2),(-2,3),(-3,-1)]
        # (1-qw)d[-log(1-qw)]/dw=q. Generate coefficients recursively.
        coeff=[b*a/(a-l) for l,b in poles]
        for n in range(1,25):
            if n>2:
                total=sum(coeff)
                check(total==sum(b*(a/(a-l))**n for l,b in poles),"pole moments")
                check(abs(total-2)<=6*(a/(a+1))**n,"tail after the central term")
                moments+=1
            coeff=[x*a/(a-l) for x,(l,b) in zip(coeff,poles)]
    counts=[1+sum((y*y+y-x**3-x**2+2*x-c)%2==0
                  for x,y in product(range(2),repeat=2)) for c in (0,1)]
    check(all((x*x-x-1)%2 for x in (0,1)),"irreducible mod 2")
    traces=[3-c for c in counts]
    check(counts==[5,1] and traces==[-2,2] and [-F(t,2) for t in traces]==[1,-1],
          "389A1 and its nonsplit twist over F2, weights in units of log 2")
    minors=0
    for q in (F(2),F(3,4),F(5,3)):
        shifts=(-2,0,3)
        a=[[q**(u-v) for v in shifts] for u in shifts]
        for i,j,r,s in product(range(3),repeat=4):
            if i<j and r<s:
                check(a[i][r]*a[j][s]==a[i][s]*a[j][r],"one pole has rank one")
                minors+=1
    print(f"41-43, VIII opening factors={factors}, kernels={kernels}, signed orders=91, square roots=81, radius pairs=6, moments={moments}, points={counts}, traces={traces}, minors={minors}")


# Sections 44-45. A 2-isogeny, consecutive power sums, spacing and median tests.
def pole_boxes_762():
    from itertools import combinations_with_replacement
    from statistics import median
    # Check the quotient map on y^2=x^3-4x at the level of squared ordinates.
    quot=0
    for x in [F(i,7) for i in range(-41,42) if i and abs(i)!=14]:
        X=x-4/x
        Y2=(x**3-4*x)*(1+4/x**2)**2
        check(Y2==X**3+16*X and Y2/64==(X/4)**3+X/4,"quotient and rescaling")
        check((3*x*x+1)**2-8*x*(x**3+x)==(x*x-1)**2,"duplication numerator")
        quot+=1
    for x in (-1,1):
        y2=x**3+x
        check(y2<0 or isqrt(y2)**2!=y2,"no rational halving point")
    # g=2. Products of at most two quadratic factors of weight one at p=3.
    seqs={}
    for tr in range(-3,4):
        s=[2,tr]
        for _ in range(44):
            s.append(tr*s[-1]-3*s[-2])
        seqs[tr]=s
    factors=[t for count in range(3) for t in combinations_with_replacement(seqs,count)]
    for m in range(1,39):
        by_window={}
        for roots in factors:
            block=tuple(sum(seqs[j][i] for j in roots) for i in range(m,m+8))
            check(block not in by_window,"eight consecutive traces")
            by_window[block]=roots
    spacing=0
    for n in (2**9,3**6,5**4):
        M,L,h=3,64,1
        K=10**6*(M+10)
        t=log(n)
        D=K*L
        R=2*K*exp(h)*n
        delta=exp(-h-2)/n
        cut=int(exp(h+1.5)*n)
        d=int(R*delta/6000)
        check(R<=exp(L) and t>=h+3 and R*h>=K*L and D*(t-h-1)>=K*L and R>=K*exp(h)*n,"(45.3)")
        check(R*delta/8192<d<R*delta/4096 and (d-1)*512/R<delta/8,"shift span")
        check(exp(h+1)*n<cut<exp(h+2)*n and 512/R<3*delta/4,"cutoff")
        for j in range(2,cut+1):
            check(log(j)-log(j-1)>delta,"neighboring logarithms")
            spacing+=1
        k=100*(M+10)*L+1
        check(4*k*8/7<=R*h/8,"spline damping")
        for r in (R/2,R,2*R,10*R):
            check(log(2*h)+(t+h+1)/2+k*log(R/(8*r))+L+M*log(1+r)<-5*L,"outer taper")
        check(log(128*pi/R)-D*(t-h-1)/2+L+M*log(1+R/2)<-5*L,"left taper")
    # A small finite interpolation system in scaled coordinates. Neumann iteration.
    nodes=[16*k for k in range(-13,14)]
    def row(u,v):
        return 1 if u==v else (sin(u-v)/(u-v))**2
    a=[[row(u,v) for v in nodes] for u in nodes]
    check(max(sum(r)-1 for r in a)<pi*pi/(3*16**2)<.5,"off-diagonal sums")
    y=[int(not u) for u in nodes]
    coeff=y[:]
    def apply(v):
        return [sum(r[j]*w for j,w in enumerate(v)) for r in a]
    for _ in range(12):
        coeff=[x+b-z for x,b,z in zip(coeff,y,apply(coeff))]
    check(max(abs(x-z) for x,z in zip(y,apply(coeff)))<1e-14 and sum(map(abs,coeff))<2,"sinc interpolation")
    tests=0
    for d,s,t,v in product((99,100,101),(-1,1),range(-6,7),(-1,1)):
        # Disjoint diagonal errors with trace norm d/100 and rank floor(d/10).
        q=d//26
        low=d//10
        noise=[s*F(d,100*q)]*q+[1000*v]*low+[0]*(d-q-low)
        for drift in (F(-1,8),F(1,8)):
            check(round(median(t+x+drift for x in noise))==t,"finite precision median")
            tests+=1
    print(f"44-45 quotient samples={quot}, local factors={len(factors)}, trace windows={38*len(factors)}, log gaps={spacing}, sinc nodes={len(nodes)}, median tests={tests}")


# Section 46. Span modulo two, conductor estimates, zero windows and quadrature.
def conductors_762():
    # The coordinates in the basis (1,1),(1,-1) retain the missing bit.
    coords=set()
    images=set()
    for x,y in product(range(2),repeat=2):
        a,b=x+y,x-y
        coords.add(((a+b)//2%2,(a-b)//2%2))
        images.add((a%2,b%2))
    check((len(coords),len(images))==(4,2),"span vs ambient reduction")
    traces=0
    for p,g in product((3,5,7,11,13,17,19),range(1,6)):
        j=1
        while 2**(2*j)<=16*g*g*p:
            j+=1
        dist=int(2*g*sqrt(p))
        rows=range(-dist,dist+1)
        check(len(set(t%2**j for t in rows))==len(rows),"Weil interval")
        traces+=len(rows)
    tails=0
    for Y,B in product((0,30,1e8,1e85,1e200),(8,15,64,99)):
        H=log(20+abs(Y))
        R=B+log(log(H))/pi
        for s,t,h in product((-1,1),(-1,0,1),(0,2,10)):
            v=s*(R-1+h)
            u=t*B/4
            check(pi*abs(v-u)+1e-10>=pi*(3*B/4-1)+log(log(H)),"triple logarithm")
            check((v-u)**2>=B+log(1+v*v),"Gaussian absorption")
            tails+=1
    certs=0
    for N,B,beta,s in product((11,27,37,389,1009),(10,40,128),(0,2,5),(-1,0,1)):
        # Use C=2 for a finite algebraic check of solving the error inequality.
        a=2*(1+beta)*log(2)/B
        b=2*exp(-B)
        z=log(N)
        v=z+s*(a+b*(1+z))
        upper=(v+a+b)/(1-b)
        star=ceil(exp(upper))+1
        check(z<=upper+1e-12 and N<=star and 1<=star-exp(upper)<3,"conductor enclosure")
        j=1+ceil(2*max(0,upper))
        check(2**j>=N and exp(-B)<6/B**3,"binary cap and relaxed bound")
        certs+=1
    moments=0
    for n in range(1,13):
        weights=[]
        nodes=[F(i,n) for i in range(n+1)]
        for x in nodes:
            coeff=[F(1)]
            for y in nodes:
                if x==y:
                    continue
                out=[F(0)]*(len(coeff)+1)
                for k,c in enumerate(coeff):
                    out[k]-=y*c/(x-y)
                    out[k+1]+=c/(x-y)
                coeff=out
            weights.append(sum(c/(k+1) for k,c in enumerate(coeff)))
        for degree in range(n+1):
            check(sum(w*x**degree for w,x in zip(weights,nodes))==F(1,degree+1),"quadrature")
            moments+=1
    for m in range(40):
        for d in (4*m+1,4*m+2,4*m+13):
            check(2*m<(d+1)//2 and 2*m<d//2+1,"rank forces both central entries to vanish")
    print(f"46 span classes={len(coords)} vs {len(images)}, Weil residues={traces}, tails={tails}, enclosures={certs}, exact quadrature moments={moments}, median ranks=120")


# Section 47. Finite Hankel, trace, pairing and sinc-lattice checks.
def discrepancy_762():
    from collections import defaultdict
    # A discrete version of the fixed point with 1/W as a positive barrier.
    base=[.1+.03*k for k in range(9)]
    w=base[:]
    weights=[.1*(j%5+1) for j in range(17)]
    def total(w,i):
        return sum(weights[i+j]*v for j,v in enumerate(w))
    for _ in range(100):
        w=[1/(1/W+total(w,i)) for i,W in enumerate(base)]
    for i,W in enumerate(base):
        check(0<w[i]<=W and abs(w[i]*total(w,i)+w[i]/W-1)<1e-13,"row balance")
    # Integer offsets encode the additive exponent vectors in radix 5.
    # Their differences agree precisely for equal quotients in this sample.
    labels={p**j:q*j for p,q in zip((2,3,5),(1,5,25)) for j in (1,2)}
    groups=defaultdict(list)
    for a,b in product(labels,repeat=2):
        groups[labels[a]-labels[b]].append(F(a,b))
    check(len(groups)==len(set(t[0] for t in groups.values())) and
          all(len(set(t))==1 and (j==0 or len(t)<=2) for j,t in groups.items()),"diagonal groups")
    def hs2(A):
        return sum(z.real*z.real+z.imag*z.imag for z in A.values())
    fourth=[]
    for phase in range(4):
        blocks={}
        for n,c in labels.items():
            # Complex symmetric, generally not Hermitian.
            a=21+c
            blocks[n]={i:(a-i, (1j)**((n+phase)%4)*(1+(i*(a-i)+n+phase)%3))
                       for i in range(59) if 0<=a-i<59}
            for i,(j,z) in blocks[n].items():
                check(blocks[n][j]==(i,z),"transpose symmetry")
        diagonal=defaultdict(complex)
        whole=defaultdict(complex)
        products=0
        for n,m in product(labels,repeat=2):
            cross={}
            for i,(j,x) in blocks[n].items():
                if j in blocks[m]:
                    k,y=blocks[m][j]
                    check(i-k==labels[n]-labels[m],"quotient on one diagonal")
                    cross[i,k]=x*y.conjugate()
                    whole[i,k]+=cross[i,k]
                    if n==m:
                        diagonal[i,k]+=cross[i,k]
            products+=hs2(cross)
        check(products==hs2(diagonal) and hs2(whole)<=3*products,"cyclicity and fourth power")
        fourth.append(int(hs2(whole)))
    primes=(2,3,5,7,11,13,17)
    surviving=[]
    for a,b,c,d in product(primes,repeat=4):
        if a*c==b*d:
            check((a,c)==(b,d) or (a,c)==(d,b),"prime pairing")
            surviving.append((a,b,c,d))
    check(len(surviving)==2*len(primes)**2-len(primes),"coincident pairings")
    # Density at the midpoint of a sum of 48 uniform variables, times 1000*pi.
    scale=F(sum((-1)**k*comb(48,k)*(24-k)**47 for k in range(24)),factorial(47))
    expect=1000*pi*float(scale)
    for u in (0,.125,.25,.37,.5,.99):
        terms=((u-k)/1000 for k in range(-5200,5201))
        lattice=fsum((sin(v)/v)**48 if v else 1 for v in terms)
        check(abs(lattice-expect)<1e-10,"Poisson lattice sample")
    for m in (1,2,7,10,31):
        tri=[(F(i,m),1-abs(F(i,m)-6)) for i in range(5*m,7*m+1)]
        check(sum(w for x,w in tri)==m and sum(x*w for x,w in tri)==6*m,"triangle symmetry")
    print(f"47 balanced rows={len(w)}, quotient groups={len(groups)}, fourth moments={fourth}, pairings={len(surviving)}, lattice shifts=6, triangles=5")


# Section 48. Local logarithms, the conformal map, samples and sparse pole measures.
def disk_residues_762():
    import cmath

    def mu(n):
        f=1
        for i in range(2,n+1):
            if n%i==0:
                n//=i
                if n%i==0:
                    return 0
                f=-f
        return f

    tests=bounded=0
    for p,formal in product((2,3,5,7,11,13),(True,False)):
        trace=[2,3-p if formal else 2-p%5]
        for k in range(2,19):
            trace.append(trace[1]*trace[k-1]-p*trace[k-2])
        # Only a formal sequence is needed for this convolution.
        local={}
        for j in range(1,len(trace)):
            local[j]=F(sum(mu(j//i)*trace[i] for i in range(1,j+1) if j%i==0),j)
            c=sum(k*local[k] for k in range(1,j) if j%k==0)
            check(c+j*local[j]==trace[j],"Euler term removed")
            reduced=F(c-trace[j],p**j)
            check(c-p**j*reduced==trace[j],"exact normalized coefficient")
            if not formal:
                # Use double precision only for the bounded trace test family.
                coeff=reduced*log(p)
                check(round(c-p**j*coeff/log(p))==trace[j],"first remaining coefficient")
                bounded+=1
            tests+=1

    def g(t):
        w=(t-1j)/(t+1j)
        theta=cmath.phase(w)
        if theta>0:
            theta-=2*pi
        u=cmath.rect(abs(w)**(2/3),theta*2/3)
        return 2j/3*(1+u)/(1-u)

    kappa=2/(3*sqrt(3))
    check(abs(g(0)-kappa)<1e-14,"image of center")
    left=right=0
    for i,j in product(range(-10,31),range(-15,16)):
        t=(i+1j*j)/10
        if i<=0 and i*i+j*j<=100 and i*i+j*j!=100:
            check(-1e-14<=g(t).real<=kappa+1e-14 and abs(g(t))<=2/3+1e-14,"left half disk")
            left+=1
        if i>0:
            check(g(t).real>=t.real-1e-13,"right half plane")
            right+=1
    for k in range(1,100):
        check(abs(g(cmath.rect(1,pi/2+pi*k/100)).real)<1e-13,"left boundary")
    for t in (2,7,17,123,512):
        check(abs(g(t)-(2/3)/cmath.tan((2/3)*atan(1/t)))<2e-10,"cotangent expression")
        check(abs(t*(g(t)-t)-5/27)<1/t**2,"coefficient at infinity")
    samples=0
    for H in (10**8,10**9,10**10):
        h=H.bit_length()
        R=H-1
        for N in (2,17,H,H*H//(10000*h),H*H//10000):
            x=max(N,H*H/(10000*h))
            for signed in (-1,-0.5,0,0.5,1):
                t=(x-1+1j*pi*N*signed)/R
                image=(2/3)/cmath.tan((2/3)*cmath.atan(1/t))
                gain=(R*image.real-x)*log(N)
                lower=(H**2/(100*x)-1)*log(N)
                check(gain>=lower>=90*log(H),"sample gain")
                samples+=1
    phases=0
    for N in (2048,8192):
        J=100*N.bit_length()
        for k in (1,2,17,J-1,J,J+1,N):
            avg=0j
            for i in range(J):
                y=pi*N*(2*i/J-1)
                z=cmath.exp(-1j*y*k/N)
                check(abs(z-cmath.exp(-1j*y*log(1+k/N)))<=pi*k*k/(2*N)+1e-10,"phase replacement")
                avg+=z/J
            check(abs(avg-((-1)**k if k%J==0 else 0))<1e-10,"averaging phases")
            phases+=1
    convex=0
    for i,j in product(range(-10,1),range(-10,11)):
        if i*i+j*j>100:
            continue
        a=complex(i/10,j/10)
        b=[abs(a)**2/abs(1-a)**2,-2*a.real/abs(1-a)**2,1/abs(1-a)**2]
        check(min(b)>=0 and abs(sum(b)-1)<1e-14,"convex weights")
        for s in (0.2j,-0.8,0.97+0.1j,1,a):
            f=b[0]+b[1]*s+b[2]*s**2
            check(abs(f-(s-a)*(s-a.conjugate())/abs(1-a)**2)<1e-14,"root pair")
            check(abs(f)<=1+1e-14 and abs(f-1)<=2*abs(1-s)+1e-14,"disk bounds")
            convex+=1
    print(f"48 Euler inversions={tests}, bounded roundings={bounded}, half disks={left}, right half plane={right}, boundary=99, sample bounds={samples}, phase means={phases}, convex checks={convex}")


# Section 49. Rotation of the observations, periodic samples and translated Sidon blocks.
def central_samples_762():
    from cmath import exp

    def e(x):
        return exp(2j*pi*x)

    omega=e(1/3)
    for n in range(1,145):
        factor=sum(omega**(j*(n-1)) for j in range(3))
        check(abs(factor-(3 if n%3==1 else 0))<1e-12,"Taylor filter")
    # Coordinates of the two arrows in the basis (1, sqrt(3)*i).
    rotations=0
    for a,b in product(range(-11,12),repeat=2):
        x,y=F(-a-b,2),F(b-a,2)
        check((-x-y,-x+y)==(a,b),"recover real residues")
        check(abs(x+1j*sqrt(3)*y-(a/omega+b/omega**2))<1e-13,"complex residue")
        rotations+=1
    check(abs(2*e(2/3)+e(1/3)-complex(-1.5,-sqrt(3)/2))<1e-14,"figure 8")
    projections=0
    for length,m in product(range(2,18),range(1,18)):
        joint=length*m//gcd(length,m)
        for residues in ({1},{0,1},{a for a in range(length) if a%3==2}):
            lifted={a for a in range(joint) if a%length in residues}
            for units in (False,True):
                def expand(n,A):
                    if units:
                        return {(a*u)%n for a in A for u in range(n) if gcd(u,n)==1}
                    return A|{(-a)%n for a in A}
                source=expand(length,residues)
                full=expand(joint,lifted)
                target=expand(m,{a%m for a in lifted})
                check(full=={a for a in range(joint) if a%length in source},"lift")
                check({a%m for a in full}==target,"project")
                check(F(len(target),m)>=F(len(source),length),"proportion")
                projections+=1
    gauss=diffs=mesh=0
    for p in (3,5,7,11,13,17,19,23,29,31,37):
        M=p**8+1
        block=[M+2*p*j+j*j%p for j in range(p)]
        check(min(b-a for a,b in zip(block,block[1:]))>p,"spacing")
        gaps={b-a for a in block for b in block if a<b}
        check(len(gaps)==p*(p-1)//2,"Sidon property")
        diffs+=len(gaps)
        roots=[e(k/p) for k in range(p)]
        for a,b in product(range(p),range(1,p)):
            value=sum(roots[(a*j+b*j*j)%p] for j in range(p))/p
            check(abs(abs(value)-1/sqrt(p))<1e-13,"quadratic frequency")
            gauss+=1
        # Evaluate the phases modulo the period before conversion to float.
        for num in range(13):
            hz=sum(e(-((num*n)%13)/13) for n in block)/p
            shifted=sum(e(-((num*(n-M))%13)/13) for n in block)/p
            check(abs(e((num*M%13)/13)*hz-shifted)<1e-13,"remove translation")
            step=1/p**3
            nearby=sum(e(-((num*(n-M))%13)/13-(n-M)*step) for n in block)/p
            check(abs(nearby-shifted)<=4*pi*p*p*step,"mesh spacing")
            mesh+=1
    print(f"49 Taylor filters=144, rotated triples={rotations}, congruence projections={projections}, Sidon gaps={diffs}, Gauss moduli={gauss}, shifted mesh checks={mesh}")


# Section 50. Exact polynomial fit, pole remainder, disk scales and Fourier recovery.
def finite_euler_762():
    from cmath import exp

    def multiply(a,b):
        c=[F(0)]*(len(a)+len(b)-1)
        for j,x in enumerate(a):
            for k,y in enumerate(b):
                c[j+k]+=x*y
        return c

    def value(a,w):
        return sum(x*w**k for k,x in enumerate(a))

    def solve(M,u):
        n=len(u)
        m=[r+[v] for r,v in zip(M,u)]
        for j in range(n):
            i=next(k for k in range(j,n) if m[k][j])
            m[j],m[i]=m[i],m[j]
            m[j]=[x/m[j][j] for x in m[j]]
            for k in range(n):
                if j!=k:
                    m[k]=[x-y*m[k][j] for x,y in zip(m[k],m[j])]
        return [row[-1] for row in m]

    fits=probes=0
    # Include |alpha|=1 and the central pole -1/16.
    for h in range(5):
        poles=[-F(1,16),F(1,4),-F(2,3),F(1)][:h]
        residues=[F(2),-F(3,7),F(5,4),-F(1,3)][:h]
        q=[F(1)]
        for a in poles:
            q=multiply(q,[1,-1/a])
        for n in (7,10,15):
            coeff=[F(7),-F(2),F(3)]+[F(0)]*(3*n-2)
            for k in range(len(coeff)):
                coeff[k]-=sum(b/a**(k+1) for a,b in zip(poles,residues))
            for i,j in product(range(h),repeat=2):
                x=sum(-b*a**(-n-1)*a**(-i)*a**(-j) for a,b in zip(poles,residues))
                check(coeff[n+i+j]==x,"Vandermonde block")
            M=[[coeff[n+i-j] for j in range(h)] for i in range(h)]
            rhs=[-coeff[n+i+1] for i in range(h)]
            found=[F(1)]+solve(M,rhs)
            check(found==q,"normalized denominator")
            numerator=multiply(found,coeff)
            check(not any(numerator[n+1:3*n+1]),"truncation")
            for w in (F(0),F(1,8),-F(1,3),F(5,3)):
                exact=7-2*w+3*w*w+sum(b/(w-a) for a,b in zip(poles,residues))
                check(value(numerator[:n+1],w)/value(found,w)==exact,"rational fit")
            fits+=1
            # Perturb the denominator so the remainder need not vanish.
            trial=q+[F(1,2**n)]
            for a,b in zip(poles,residues):
                local=multiply(trial,[-b/a**(j+1) for j in range(n+1)])
                for w in (-F(1,3),F(1,10),F(3,2)):
                    exact=b*value(trial,w)/(w-a)
                    rem=b*value(trial,a)/(w-a)*(w/a)**(n+1)
                    check(exact-value(local[:n+1],w)==rem,"pole remainder across radius")
                    probes+=1
    scales=0
    for a,j in product((100,300,800),range(8)):
        H=2**j*a
        for i in range(j+1):
            s=2**i*a
            for k in range(12):
                z=s+s*exp(2j*pi*k/12)/2
                check(z.real>=a/2-1e-12 and abs((z-H)/(16*H))<=1/4,"figure 9")
                scales+=1
        for logb in (1,7,15,100,321):
            N=H//100*logb
            n=N//200
            check(18*N-H//2*logb<=-32*N and 15*n+32*n<N/2,"bit exponents")
    dft=0
    for N in (8,15,32,51):
        rho=0.6
        samples=[1/(1-rho*exp(2j*pi*k/N)) for k in range(N)]
        for m in range(N):
            a=sum(y*exp(-2j*pi*k*m/N) for k,y in enumerate(samples))/N
            check(abs(a-rho**m/(1-rho**N))<5e-14,"Fourier alias")
            dft+=1
    print(f"50 rational fits={fits}, exact remainders={probes}, circle points={scales}, scale bounds=120, Fourier coefficients={dft}")


# Section 50.1. Local invariants and examples of equality in the density bound.
def one_count_762():
    smith=0
    for ell in (2,3,5,7):
        for k in (1,2,3):
            for e in range(k):
                # List the solutions mod ell^(2k), then reduce, not conversely.
                image={x%ell**k for x in range(ell**(2*k)) if x*ell**e%ell**(2*k)==0}
                check(image=={0},"bounded elementary divisor")
                smith+=1
            check({x%ell**k for x in range(ell**(2*k))}==set(range(ell**k)),"free coordinate")
    split=inert=0
    for l in range(5,101,2):
        if any(l%p==0 for p in range(2,l)):
            continue
        points=1+sum((y*y-x**3+x)%l==0 for x,y in product(range(l),repeat=2))
        trace=l+1-points
        if l%4==3:
            check(trace==0,"inert point count")
            inert+=1
        else:
            # Sum x^m(x^2-1)^m over the field, with m=(l-1)/2.
            coeff=(-1)**((l-1)//4)*comb((l-1)//2,(l-1)//4)
            check(trace%l==coeff%l!=0,"split point count")
            split+=1
    def mul(u,v):
        i,j=u
        k,h=v
        return ((i+(-1)**j*k)%4,(j+h)%2)
    elements=list(product(range(4),range(2)))
    central={u for u in elements if all(mul(u,v)==mul(v,u) for v in elements)}
    check(central=={(0,0),(2,0)},"dihedral center")
    for u in elements:
        check(any(mul(v,u)==mul(mul((2,0),u),v) for v in elements)==(u not in central),"opposite conjugates")
    cases=0
    for m in range(5):
        g=2**m
        hits=0
        for factors in product(elements,repeat=m):
            for cm,psi in product((-1,1),repeat=2):
                hits+=cm==1 and psi==-1 and all(x in central for x in factors)
                cases+=1
        check(F(hits,4*8**m)==F(1,4*g*g),"component ratio")
        check(F(hits,8*8**m)==F(1,8*g*g),"alternating records")
    print(f"50.1 Smith reductions={smith}, split primes={split}, inert primes={inert}, dihedral elements={len(elements)}, component tests={cases}")


# Sections 50.2-3. Dimension gaps, rational means, finite majority counts.
def count_lists_762():
    def partitions(n,top):
        if not n:
            yield ()
            return
        for i in range(min(n,top),0,-1):
            for tail in partitions(n-i,i):
                yield (i,)+tail
    n_parts=0
    for g in range(1,9):
        for sizes in partitions(4*g,2*g):
            if sizes!=(2*g,2*g):
                check(sum(x*x for x in sizes)<=8*g*g-4*g+2,"matrix sizes")
            n_parts+=1
        for sizes in partitions(2*g,2*g-1):
            check(4*g*g-sum(x*x for x in sizes)>=2*(2*g-1),"proper centralizer")
    for g in range(1,257):
        check(2*g*g*(8*g*g-4*g+2)<(4*g*g-g+1)**2,"mixed inner product")
        if g&(g-1):
            check((8*g*g-2*g+1)*F(16*g+1,32*g**3)<4,"pair distance")
            check(F(9,8*g*g)>=F(2,8*g*g-2*g+1)>F(1,4*g*g),"density gap")
        if g>=9 and ((g-1)&(g-2))==0:
            q=(g-1)//4
            check(F(q-1,q*q)+F(1,q**3)>1-F((g-1)**2,g*g),"elliptic summand")
    from cmath import exp
    from math import pi
    for d in range(2,161):
        roots=[exp(2j*pi*k/d) for k in range(d) if gcd(k,d)==1]
        m=sum(roots)/len(roots)
        check(abs(m.imag)<1e-13 and m.real<=0.5+1e-14,"primitive root mean")

    rows=[]
    for q,poly in ((2,3),(4,7),(8,11)):
        # Polynomial basis over F2, with x+1, x^2+x+1 or x^3+x+1.
        def mul(a,b):
            r=0
            while b:
                if b&1:
                    r^=a
                b>>=1
                a<<=1
                if a>=q:
                    a^=poly
            return r
        def chi(t):
            u=0
            for _ in range(q.bit_length()-1):
                u^=t
                t=mul(t,t)
            check(u in (0,1),"absolute trace")
            return 1-2*u
        inv={a:next(b for b in range(q) if mul(a,b)==1) for a in range(1,q)}
        candidates=list(product(range(q),repeat=2))
        correlation=[0]*len(candidates)
        for a,b,c in product(range(q),repeat=3):
            signs=[chi(mul(a,x)^mul(b,y)^mul(c,mul(x,y))) for x,y in candidates]
            total=sum(signs)
            expected=q*chi(mul(mul(a,b),inv[c])) if c else q*q*int(a==b==0)
            check(total==expected,"majority character sum")
            # Average the independent tie break exactly.
            vote=(total>0)-(total<0)
            for i,z in enumerate(signs):
                correlation[i]+=z*vote
        delta=F(q-1,q*q)+F(1,q**3)
        check({F(c,q**3) for c in correlation}=={delta},"all candidate correlations")
        density=(1-delta)/4
        rows.append((q,str(delta),str(density)))
        check(q*q<=int(1/delta**2),"list bound")
    check(rows[0]==(2,"3/8","5/32"),"four elliptic classes")
    print(f"50.2-3 partitions={n_parts}, dimension bounds=256, root means=159, (q, correlation, density for g=1)={rows}")


# Sections 50.4-5. A certified model integral, selection and local twist conditions.
def period_and_twists_762():
    # F=y^2-1-t/8, J=1/2. On |y-1|<=1/4 the fixed point map
    # 1+t/16-(y-1)^2/2 sends |t|<=2 strictly inside.
    radius=F(1,4)
    check(F(2,16)+radius**2/2<radius and radius<F(1,2),"strict contraction")
    # h=sqrt(1+t/8). Its integral is 16/3*((9/8)^(3/2)-1).
    # Check bounds by exact squaring; do not round the square root.
    coeff=F(1)
    partial=F(0)
    total=0
    for j in range(129):
        if j:
            coeff*=F(3-2*j,16*j)
        partial+=coeff/(j+1)
        err=F(5,4*2**j)
        low=1+(partial-err)*F(3,16)
        high=1+(partial+err)*F(3,16)
        check(0<low and low**2<=F(9,8)**3<=high**2,"integrated Taylor remainder")
        total+=1
    # Two erroneous entries precede the first correct entry. Use a model
    # volume only; selection from real observations is not certified here.
    chosen=[]
    for B in range(2,258):
        values=[F(1),F(21,20),F(11,10)]
        estimate=values[-1]+F(1,B*B)
        near=[x+F((-1)**B,4*B) for x in values]
        chosen.append(next(i for i,y in enumerate(near) if abs(y-estimate)<=F(1,B)))
        if B>=32:
            check(chosen[-1]==2,"stable finite example")
    check(set(chosen)=={0,1,2},"coarse alternatives")
    local=0
    for d in (-239,-119,241,601,721,1321):
        check(d%120==1 and all(d%(i*i) for i in range(2,isqrt(abs(d))+1)),"discriminant")
        for p in (2,3,5):
            # Use the complete local square criterion before the finite tests.
            check((d%8==1 if p==2 else pow(d,(p-1)//2,p)==1),"local square")
            for e in range(1,5):
                check(any((x*x-d)%p**e==0 for x in range(p**e)),"finite level")
                local+=1
    print(f"50.4-5 exact integral enclosures={total}, selection cutoffs={len(chosen)}, local squares={local}")


# Section 51. Finite trigonometric sums, jump identity and the atom at log 2.
def sharp_windows_762():
    from cmath import exp
    # Discrete average on a whole period. No nonzero difference of frequencies
    # is a multiple of the grid size. This is a finite model, not a zero list.
    n=128
    shifts=[2*pi*j/n for j in range(n)]
    mult={1:1,2:3,3:1,7:2,11:4,17:1}
    wave=[sum(2*m*sin(t*y)/t for t,m in mult.items()) for y in shifts]
    check(abs(sum(wave)/n)<2e-13,"mean")
    variances=[]
    for j,h in enumerate(shifts):
        products=[(a,wave[(i+j)%n]) for i,a in enumerate(wave)]
        cov=sum(a*b for a,b in products)/n
        var=sum((a-b)**2 for a,b in products)/n
        check(abs(cov-sum(2*(m/t)**2*cos(t*h) for t,m in mult.items()))<2e-12,"covariance")
        check(abs(var-sum(4*(m/t)**2*(1-cos(t*h)) for t,m in mult.items()))<2e-12,"variance")
        variances.append(var)
    for t in range(1,n//2):
        coef=sum(v*exp(-1j*t*h) for v,h in zip(variances,shifts))/n
        check(abs(coef+2*(mult.get(t,0)/t)**2)<3e-12,"variance spectrum")
    # Split the integral at each jump of A; combine r*gamma and log(sqrt(2)/L*) in c.
    knots=[(log(p),log(d/p)) for p,d in [(2,5),(3,4),(5,5),(7,9),(11,7),(13,15),(17,20)]]
    def A(x):
        return sum(w for t,w in knots if t<=x)
    trials=0
    cuts=[0.5,1.0,1.5,2.0,2.5,3.0]+[t for t,_ in knots]
    for r,c,y,z in product(range(4),(-1.5,0.0,2.3),cuts,cuts):
        if y>=z:
            continue
        def R(x):
            return x*(A(x)-r*log(x)-c)
        def primitive(x,a):
            return x*(a-r*(log(x)-1)-c)
        grid=[y]+[t for t,w in knots if y<t<z]+[z]
        integral=sum(primitive(b,A(a))-primitive(a,A(a)) for a,b in zip(grid,grid[1:]))
        direct=sum(t*w for t,w in knots if y<t<=z)
        check(abs(direct-(r*(z-y)+R(z)-R(y)-integral))<5e-14,"open-left prime window")
        trials+=1
    for z in (0.25,1,2,7,23):
        check(abs(-(log(z)-log(2*z))/2-log(2)/2)<1e-15,"square correction")
    counts=[]
    for c in (0,1):
        pts=[(x,y) for x,y in product(range(2),repeat=2) if (y*y+y-x**3-x**2+2*x-c)%2==0]
        counts.append(1+len(pts))
    weights=[-F(3-x,2) for x in counts]
    check(counts==[5,1] and weights==[1,-1],"weights in units of log 2")
    print(f"51 grid={n}, frequencies={n//2-1}, jump windows={trials}, square corrections=5, points={counts}, weights/log(2)={list(map(int,weights))}")


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    for file, expected in (
        ("original/0762/build/main.tex", "b16e68addb25aa6f264e064f3fcb8b9ae0110fb1ffc1ad444e615012be8e8d88"),
        ("translated/0762/main.tex", "d7c7f6bdfbd68d199c80b0dce171d103f4902534d6a0e353efc88bdc633608f4"),
    ):
        check(sha256((root/file).read_bytes()).hexdigest()==expected,file)
    opening_762()
    measures_762()
    realplaces_762()
    residue_762()
    systems_762()
    moving_762()
    tail_762()
    windings_762()
    pins_762()
    reflection_762()
    masks_762()
    columns_762()
    reduction_762()
    continuation_762()
    descent_762()
    horizons_762()
    clocks_762()
    strips_762()
    branches_762()
    probes_762()
    nonroots_762()
    transfer_762()
    determinant_762()
    legs_762()
    charts_762()
    projected_762()
    jet_action_762()
    bridge_masks_762()
    corrections_762()
    volumes_762()
    translated_charts_762()
    disk_estimates_762()
    zeros_and_chords_762()
    central_and_phase_762()
    pole_boxes_762()
    conductors_762()
    discrepancy_762()
    disk_residues_762()
    central_samples_762()
    finite_euler_762()
    one_count_762()
    count_lists_762()
    period_and_twists_762()
    sharp_windows_762()

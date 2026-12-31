"""Finite calculations for paper 0762. These checks do not prove the general theorems."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, floor, gcd, isclose, isqrt, log, prod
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


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    for file, expected in (
        ("original/0762/build/main.tex", "b16e68addb25aa6f264e064f3fcb8b9ae0110fb1ffc1ad444e615012be8e8d88"),
        ("translated/0762/main.tex", "2b70af5c24417daa9cb5c4ba49477f1927b7547994d2af806f466c35e63bb5d5"),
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

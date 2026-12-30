"""Finite consistency checks for 0761. No verification of the main theorems."""
from fractions import Fraction as F
from pathlib import Path
import hashlib, json


def check(ok, what):
    if not ok:
        raise ValueError(what)


def cremona(download):
    """Intro. Compare the 16 labels in arXiv:2409.01350v2, Theorem 1.7
    with Theorem 10.12(iii). Four other curves are used in the text.
    The first column is a 1-based row of John Cremona's allcurves table.
    """
    path = 'allcurves/allcurves.00000-09999'
    commit = '6fedd3ab463a70e52061ebc0b04832ad19fd2e01'
    models = {
        '32a2': (59, [0, 0, 0, -1, 0]),
        '46a1': (111, [1, -1, 0, -10, -12]),
        '62a1': (163, [1, -1, 1, -1, 1]),
        '66b1': (183, [1, 1, 1, -2, -1]),
        '69a1': (192, [1, 0, 1, -1, -1]),
        '77c1': (223, [1, 1, 0, 4, 11]),
        '94a1': (276, [1, -1, 1, 0, -1]),
        '105a1': (321, [1, 0, 1, -3, 1]),
        '106d1': (330, [1, 1, 0, -27, -67]),
        '114b1': (358, [1, 1, 0, -95, -399]),
        '115a1': (364, [0, 0, 1, 7, -11]),
        '118c1': (377, [1, 1, 1, -4, -5]),
        '118d1': (378, [1, 1, 0, 56, -192]),
        '141b1': (466, [1, 1, 1, -8, -16]),
        '141c1': (468, [1, 0, 0, -2, 3]),
        '141e1': (473, [0, 1, 1, -26, -61]),
        '142c1': (476, [1, -1, 0, -1, -3]),
        '389a1': (1613, [0, 1, 1, -2, 0]),
        '800a1': (3892, [0, 0, 0, -25, 0]),
        '800a4': (3895, [0, 0, 0, 100, 0]),
    }
    extra = {'32a2': (0,4), '389a1': (2,1), '800a1': (1,4), '800a4': (1,2)}
    if download:
        from urllib.request import Request, urlopen
        url = 'https://raw.githubusercontent.com/JohnCremona/ecdata/' + commit + '/' + path
        from http.client import HTTPException
        from time import sleep
        for attempt in range(3):
            try:
                with urlopen(Request(url, headers={'User-Agent': 'Translation-table-check/1.0'}), timeout=75) as f:
                    data = f.read(3000000)
                break
            except (OSError, HTTPException):
                if attempt == 2:
                    raise
                sleep(attempt+1)
        blob = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
        digest = hashlib.sha256(data).hexdigest()
        check(blob == 'baab5801d7f81e1d5c44f5eb5acf4f1e100bc90b', 'data blob')
        check(digest == '259f3846329395b371e8079c77a6f1097adaebc98a054974573e241416efa968', 'data SHA256')
        rows = data.decode('ascii').splitlines()
        for label, (i, model) in models.items():
            row = rows[i-1].split()
            check(''.join(row[:3]) == label and json.loads(row[3]) == model, label)
            if label in extra:
                check(tuple(map(int,row[4:6])) == extra[label], label+' rank and torsion')
        print('allcurves: checked', len(models), 'rows in', blob, digest)
    def count(m, p):
        a, b, c, d, e = m
        pts = [(x,y) for x in range(p) for y in range(p)
               if (y*y+a*x*y+c*y-x**3-b*x*x-d*x-e) % p == 0]
        return len(pts)+1  # point at infinity; include the singular point at bad reduction
    traces = {k: 4-count(m,3) for k, (_,m) in models.items() if k not in extra}
    print('traces at 3:', traces)
    check(len(traces) == 16 and sum(a != 0 for a in traces.values()) == 11, 'condition (iii)')
    check(traces['77c1'] == 2, '77c1')
    e = models['389a1'][1]
    check(count(e,2) == 5, 'E at 2')
    f0, f1 = [0,-2,0,-8,-2], [0,-4,0,-32,-16]
    counts = [count(x,3) for x in (e,f0,f1)]
    check(counts == [6,6,2] and F(counts[2]**2, counts[0]*counts[1]) == F(1,9), 'local quotient at 3')
    print('389a1 and twists, counts at 3:', counts, 'local quotient at 1: 1/9')


def check_tree(source):
    """Section 4. Check every printed residue and the prefix tree, not only the leaves."""
    import re
    root = source.index(r'\node (r) {$*$}')
    end = source.index(r'\end{tikzpicture}', root)
    block = source[root:end]
    check(r'\foreach \depth/\modulus in {1/2,2/4,3/8}' in block, 'moduli')
    mark = block.split(r'\foreach')[0]
    pat = re.compile(r'child\s*\{node(\[last\])?\s*\{\$(\d+)\\to(\d+)\$\}|[};]')
    pos = mark.index('child')
    count = [0,0,0,0]
    rows = []
    def visit(x, j):
        nonlocal pos
        match = pat.search(mark, pos)
        check(match and not mark[pos:match.start()].strip(), 'node')
        check(match.group(2) is not None, 'missing node')
        y = (x+1) % (1<<j)
        check((int(match[2]),int(match[3])) == (x,y), 'value at depth '+str(j))
        check(bool(match[1]) == (j>=2 and x%4==3), 'highlight')
        rows.append((j,x,y))
        count[j] += 1
        pos = match.end()
        if j < 3:
            visit(x, j+1)
            visit(x+(1<<j), j+1)
        end_node = pat.search(mark, pos)
        check(end_node and end_node[0] == '}' and not mark[pos:end_node.start()].strip(), 'child end')
        pos = end_node.end()
    visit(0,1)
    visit(1,1)
    check(mark[pos:].strip() == ';' and count == [0,2,4,8], 'complete prefix tree')
    for j in (1,2,3):
        level = {x:y for k,x,y in rows if k==j}
        check(set(level.values()) == set(range(1<<j)), 'permutation')
        h = 1 << (j-1)
        for x in range(h):
            check({level[x],level[x+h]} == {(x+1)%h,(x+1)%h+h}, 'siblings')
    print('Figure 2, 14 nodes, 7 sibling pairs:',rows)


def check_jets(source):
    """Section 8, finite formal checks only. Pairs denote a + b*sqrt(2)."""
    from math import comb, factorial
    for line in (r't=\frac{1+w}{1-w}',r'z=\phi(t)=t-1+\sqrt{1+t}-\sqrt2',
                 r'p_j(t)=e^{j^{1/6}}[w^j]\exp(-(t-b)z)',
                 r'(t_i-t_j)+(t_j-t_k)=t_i-t_k'):
        check(line in source, 'jet formula: '+line)
    m = 18
    zero, one = (F(0),F(0)), (F(1),F(0))
    identity = [one]+[zero]*m
    def add(items):
        a=b=F(0)
        for x,y in items:
            a+=x
            b+=y
        return a,b
    def scale(c,x):
        return c*x[0],c*x[1]
    def mul(x,y):
        return (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def conv(x,y):
        return [add(mul(x[k],y[i-k]) for k in range(i+1)) for i in range(m+1)]
    def by_derivative(z,t):
        a=[one]
        for i in range(1,m+1):
            a.append(scale(-t/i,add(scale(k,mul(z[k],a[i-k])) for k in range(1,i+1))))
        return a
    def powers(z):
        out=[identity]
        for k in range(m):
            out.append(conv(out[-1],z))
        return out
    def by_powers(p,t):
        return [add(scale((-t)**k/factorial(k),p[k][i]) for k in range(i+1)) for i in range(m+1)]
    root = [(F(0),F(comb(2*k,k),4**k)) for k in range(m+1)]
    check(conv(root,root)==[(F(2),F(0))]*(m+1), 'branch square')
    g = [zero]+[(F(2),x[1]) for x in root[1:]]
    linear = [zero,(F(5,3),F(0))]+[zero]*(m-1)
    for z in (linear,g):
        p=powers(z)
        a,b,r=F(3,10),F(2,15),F(1,12)
        rows={}
        # The algebra applies to jets unscaled by exp(j**(1/6)).
        for t in (a,b,a+b,a-r,-r,-a):
            rows[t]=by_derivative(z,t)
            check(rows[t]==by_powers(p,t),'jet recurrence')
        check(conv(rows[a],rows[b])==rows[a+b],'triangle')
        check(conv(rows[a],rows[-r])==rows[a-r],'shift')
        check(conv(rows[a],rows[-a])==identity,'return')
    print('Unscaled jets over Q(sqrt(2)), degree 0 through',m,
          'for R=5/3 and g: 12 series, triangle, shift and return')


def check_guards(source):
    """Check the finite order and zero/critical edge pattern of section 9."""
    from itertools import combinations
    import re
    from math import comb
    m = re.search(r'Process edge types in the order\s+\\\[(.*?)\\\]',source,re.S)
    check(m is not None,'edge order')
    order=re.findall('[ABC]{2}',m.group(1))
    check(order==['BB','AB','AA','CA','CB','CC'],'types')
    check('except for the patterns $CAA,ABB,CAB$' in source,'exceptions')
    check(r'$|A|\ge3|B|$' in source and r'$|C|\ge3|A|$' in source,'sizes')
    for b in (1,2,3,4):
        a=3*b+b%2
        c=3*a
        v='C'*c+'A'*a+'B'*b
        n=len(v)
        edges=list(combinations(range(n),2))
        def key(e):
            i,j=e
            kind=v[i]+v[j]
            return (order.index(kind),j if kind in ('AB','CA') else -j,i)
        seq={e:k for k,e in enumerate(sorted(edges,key=key))}
        critical=set()
        inactive=set()
        for first,second in (('C','A'),('A','B')):
            left=[i for i,u in enumerate(v) if u==first]
            right=[i for i,u in enumerate(v) if u==second]
            for k,j in enumerate(right):
                begin=len(right)+2*k
                for i in left[begin:begin+2]:
                    critical.add((i,j))
                    inactive.update((i,u) for u in right[:k])
                check(sum(u==j for _,u in critical)==2,'two critical edges')
                check(not any((i,j) in critical|inactive for i in left[:len(right)]),'early vertices')
        check(critical.isdisjoint(inactive),'edge classes')
        check(len(critical)==2*(a+b),'critical total')
        check(not any(v[i]!='A' and v[j]!='A' for i,j in inactive),'positive list')
        count=hits=0
        for x,y,z in combinations(range(n),3):
            pattern=v[x]+v[y]+v[z]
            guard=(x,z) if pattern in ('CAA','ABB','CAB') else (x,y)
            rest={(x,y),(x,z),(y,z)}-{guard}
            check(all(seq[guard]>seq[e] for e in rest),('precedence',pattern))
            if guard in inactive or guard in critical:
                check(pattern in ('CAA','ABB') and (x,y) in inactive,'prescribed guard')
                hits+=1
            count+=1
        check(count==comb(n,3),'triangles')
        print('Lists (C,A,B):',(c,a,b),len(critical),'critical,',len(inactive),
              'zero,',count,'triangles,',hits,'with a prescribed guard')


def check_probe(source):
    """Sections 13 and 14, degree-zero matrix examples and samples of depth bounds."""
    import re
    from itertools import product
    plain = re.sub(r'\s+', '', source.replace(r'\ ',''))
    for word in (r'T|_{Z_i}=U_{ji}+U_{li}-U_{lj}U_{ji}',r't_{C_iX}D_jD_l=',
                 r'(P_X+H_1)(P_X-H_1)\simeqP_X',r'1\le2^j\lambda<2',
                 r'a=11-\log\lambda',r"d'-e^{-a}f'\ge\lambda(1-100e^{-11})d-1"):
        check(word in plain, word)
    # With X, B and C equal, transfers identities, evaluation the dual pairing,
    # coevaluation tensor D, the return takes a tensor A to the matrix A.
    # The four-step route inserts D, contracts the inner two indices.
    def route(A,D):
        z = [0]*4
        for b,l,c,r in product(range(2),repeat=4):
            if l==c:
                z[2*b+r] += A[2*b+l]*D[2*c+r]
        return tuple(z)
    def multiply(A,B):
        a,b,c,d = A
        e,f,g,h = B
        return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h
    def sub(A,B):
        return tuple(a-b for a,b in zip(A,B))
    eye=(1,0,0,1)
    zero=(0,)*4
    seen=asymmetric=0
    for D in (((1,2,3,4),(0,2,1,-1),(1,1,-1,2)),
              tuple((1,k,0,1) for k in (-1,2,3))):
        for i in range(3):
            j,l = sorted({0,1,2}-{i})
            H,K = sub(eye,D[j]),sub(eye,D[l])
            for k in range(4):
                A=tuple(int(k==b) for b in range(4))
                x=route(A,D[j])
                y=route(A,D[l])
                both=route(x,D[l])
                check(both==multiply(A,multiply(D[j],D[l])),'j followed by l')
                check(sub(sub(A,x),sub(y,both))==multiply(A,multiply(H,K)),'return signs')
                asymmetric += both!=route(y,D[j])
                seen += 1
        if D[0][2]==0:
            H=[sub(eye,M) for M in D]
            check(all(multiply(x,y)==zero for x,y in product(H,repeat=2)),'square-zero example')
            check(multiply(sub(eye,sub(zero,H[0])),D[0])==eye,'normalization')
    check(asymmetric>0, 'mix order is distinguishable')
    print('Probe column samples:',seen,'distinguish reversed order:',asymmetric)

    # Exact interval checks: e > 2, test both endpoints of an enclosing
    # interval for exp(-10) or exp(-11). Each difference is affine in it.
    scales=sorted({F(a,b) for b in range(1,18) for a in range(1,b+1)} |
                  {F(1,2**i) for i in range(1,13)})
    count=0
    for lam in scales:
        j=0
        while 2**j*lam<1:
            j+=1
        check(1<=2**j*lam<2 and 2**j<2/lam,'reference copies')
        for d in (1,2,3,11,101,1000):
            for f in (0,1,d,99*d,100*d-1):
                for inp,out in product((False,True),repeat=2):
                    actual_d=int(lam*d) if inp else d
                    actual_f=int(lam*f) if out else f
                    check(actual_d>=lam*d-1 and actual_f<=f,'floors')
                    for q in (F(0),F(1,2**(11 if inp!=out else 10))):
                        left=actual_d-(lam if inp!=out else 1)*q*actual_f
                        right=(1-100*q)*d
                        if inp or out:
                            right=lam*right-1
                        check(left>=right and 1-100*q>0,'mixed scale margin')
                    count+=1
    print('Reference scales including identity:',len(scales),'depth samples:',count)


def check_regulator(source):
    """Section 16. Bernoulli normalization, integral identities and signs on finite inputs."""
    from math import comb, factorial
    from itertools import product
    import re
    s = re.sub(r'\s+', '', source)
    for line in (r'-\frac{D^{t+1}}{t+2}B_{t+2}(\{P_1/D\})',
                 r'theorderis$D^3/120$andtheloopcoefficientis$-D^3/120$',
                 r'\frac{(-1)^t(\tau-\bar\tau)^{t+1}}{(t+1)h_\tau^{t+1}\barh_\tau}',
                 r'\lim_{s\to0}sC(s)=-\frac{1}{2\pi^2(2i)^{t+2}}',
                 r'\pii^{t+1}2^t\cdot2\cdot2=-\frac1{2\pii}=\vartheta^{-1}'):
        check(line in s,'regulator: '+line)
    B=[F(1)]
    for j in range(1,15):
        B.append(-sum(comb(j+1,k)*B[k] for k in range(j))/(j+1))
    check(B[4]==-F(1,30),'B4')
    count=0
    for D in (5,6,11,37):
        for t in range(1,13):
            a=t+2
            for p in range(D):
                u=F(p,D)
                Ba=sum(comb(a,k)*B[k]*u**(a-k) for k in range(a+1))
                order=-(D**(t+1))*Ba/a
                # Width D times b times the v_1=0 sum, cancelling powers of 2*pi*i.
                loop=D*(D**t*factorial(t+1))*Ba/factorial(a)
                check(order==-loop,'loop sign')
                if t==2 and p==0:
                    check(order==F(D**3,120) and loop==-F(D**3,120),'t=2')
                count+=1
    print('B4:',B[4],'residue and loop cases:',count,
          'D=5, t=2, P=1/D:',F(5**3,120),-F(5**3,120))

    # Exact arithmetic in Q(i), including the case h_1 = 0.
    def add(*args):
        return tuple(sum(x) for x in zip(*args))
    def scale(a,z):
        return a*z[0],a*z[1]
    def mul(z,w):
        a,b=z
        c,d=w
        return a*c-b*d,a*d+b*c
    def power(z,k):
        if k<0:
            norm=sum(q*q for q in z)
            z=scale(F(1,norm),(z[0],-z[1]))
            k=-k
        a=F(1),F(0)
        for _ in range(k):
            a=mul(a,z)
        return a
    def diff(x,y):
        return add(x,scale(-1,y))
    integrals=0
    for x,y in [(0,1),(F(2,3),F(5,4)),(-2,F(7,5))]:
        lo,hi=(F(x),-F(y)),(F(x),F(y))
        for t in range(1,13):
            for h,k in [(0,1),(0,-2),(1,0),(2,-3),(-3,4)]:
                b=add(scale(h,lo),(k,0))
                c=add(scale(h,hi),(k,0))
                if h:
                    # Substitute u = h*z+k, expand (b-u)^t and integrate each Laurent term.
                    terms=[]
                    for j in range(t+1):
                        m=j-t-1
                        factor=F((-1)**j*comb(t,j),m*h**(t+1))
                        terms.append(scale(factor,mul(power(b,t-j),diff(power(c,m),power(b,m)))))
                    lhs=add(*terms)
                else:
                    terms=[]
                    for j in range(t+1):
                        v=F((-1)**j*comb(t,j),(j+1)*k**(t+2))
                        terms.append(scale(v,mul(power(lo,t-j),diff(power(hi,j+1),power(lo,j+1)))))
                    lhs=add(*terms)
                rhs=scale(F((-1)**t,t+1),mul(power(diff(hi,lo),t+1),power(mul(power(c,t+1),b),-1)))
                check(lhs==rhs,'endpoint integral')
                integrals+=1
    i=(0,1)
    for t in range(1,13):
        a=t+2
        for D in (5,6,11,37):
            # Coefficients after stripping pi^(-2) in the residue.
            b2=F((D**t*factorial(t+1))**2,2**(2*a)*(-1)**a)
            front=scale(F((-1)**(t+1),2*(t+1))*b2,power(scale(2,i),a))
            gamma=F((-1)**t,D**(2*t)*factorial(t+1)*factorial(t))
            res=scale(gamma,front)
            check(res==scale(-F(1,2),power(scale(2,i),-a)),'residue of C')
            # One power of pi removed in the angular integral. Two factors of 2.
            final=scale(4*2**t,mul(res,power(i,t+1)))
            check(final==(0,F(1,2)),'coefficient of pi^(-1)')
    print('Exact Q(i) integrals:',integrals,'residue normalizations:',48,'final factor i/(2*pi)')


def check_moments(source):
    """Small finite counts and Bernoulli identities in the cyclotomic comparison."""
    from itertools import product
    from math import comb, gcd
    for fragment in (r'$q^{2a-1}$',r'$4\mid\#E_*(\mathbb F_\ell)$',
                     r'$b_v=\lfloor av/K\rfloor$',r'$v^{t+1}(ab_v+(a-a^2)/2)$',
                     r'(a^2-a^{-t})\frac{M^{t+1}}{t+2}B_{t+2}(v_0/M)'):
        check(fragment in source,'sample formula: '+fragment)
    for q in (2,3,5,7):
        lines=[(1,y) for y in range(q)]+[(0,1)]
        def lines_through(x,y):
            return {i for i,(r,s) in enumerate(lines) if (x*s-y*r)%q==0}
        through={(x,y):lines_through(x,y) for x,y in product(range(q),repeat=2)}
        bases=0
        for u,v in product(through,repeat=2):
            multiplicity=1-len(through[u]&through[v])+q*int(u==v==(0,0))
            check(multiplicity==int((u[0]*v[1]-u[1]*v[0])%q!=0),'line correction')
            bases+=multiplicity
        check(bases==(q*q-1)*(q*q-q),'ordered bases')
        for a in range(1,4):
            counts=[0]*len(lines)
            for x,y in product(range(q**a),repeat=2):
                for i in through[x%q,y%q]:
                    counts[i]+=1
            check(counts==[q**(2*a-1)]*len(lines),'line count')
    print('Ordered pairs and line counts: q=2,3,5,7 and a=1,2,3')
    primes=[n for n in range(3,258,2) if all(n%d for d in range(2,n) if d*d<=n)]
    multipliers={}
    for ell in primes:
        points=[(x,y) for x,y in product(range(ell),repeat=2) if (y*y-x**3+x)%ell==0]
        check([x for x,y in points if not y]==[0,1,ell-1],'rational 2-torsion')
        order=1+len(points)
        trace=ell+1-order
        quotient=1+F(1-trace,ell)
        check(order%4==0 and quotient==F(order,ell) and quotient.numerator%4==0,'auxiliary multiplier')
        # Example with D=32, p=2, M=L=64 and trivial character.
        if ell%64==1:
            multipliers[ell]=str(quotient)
    print('E_* at',len(primes),'odd primes through 257. Multipliers with ell=1 mod 64:',multipliers)
    B=[F(1)]
    for n in range(1,9):
        B.append(-sum(comb(n+1,j)*B[j] for j in range(n))/(n+1))
    def poly(n,x):
        return sum(comb(n,j)*B[j]*x**(n-j) for j in range(n+1))
    samples=checks=0
    for p,M in [(2,64),(3,729)]:
        a=1+6*M
        check(gcd(a,6*M)==1,'smoothing integer')
        for j in range(1,4):
            K=M*p**j
            for v0 in (0,1,M//2,M-1):
                I=list(range(v0,K,M))
                check(sorted(a*v%K for v in I)==I,'residue permutation')
                for v in I:
                    x=F(v,K)
                    r=(a*v-1)//K
                    if x==0:
                        r=0
                    lhs=F(a*a-1,12)+F(a-a*a,2)*x+r*a*x-r*(r+1)//2
                    rhs=(a*a*poly(2,x)-poly(2,a*x%1))/2
                    check(lhs==rhs,'theta expansion')
                    samples+=1
                for t in range(1,7):
                    n=t+2
                    factor=F(K**(t+1),n)
                    summed=0
                    for v in I:
                        x=F(v,K)
                        b=a*v//K
                        term=factor*(a*a*poly(n,x)-F(1,a**t)*poly(n,a*x-b))
                        summed+=term
                        # Remove terms of positive K-degree by testing the two lowest
                        # coefficients separately. In B_n(a*v/K-b) they are B_0 and B_1(-b).
                        for r in (2,n):
                            c=F(a)**(2-r)
                            extra=F(v**(n-r),r)
                            low=extra*(a*a*v**r-c*(a*v)**r)
                            constant=extra*r*(a*a*B[1]*v**(r-1)-c*(B[1]-b)*(a*v)**(r-1))
                            check(low==0 and constant==v**(t+1)*(a*b+F(a-a*a,2)),'low orders')
                    target=(a*a-F(1,a**t))*F(M**(t+1),n)*poly(n,F(v0,M))
                    check(summed==target,'Bernoulli distribution')
                    checks+=1
    print('Theta order cases:',samples,'Bernoulli distributions:',checks,'p=2,3')


def check_local_units(source):
    """Finite expansions in u=q^(1/N); no appeal to any reciprocity law."""
    from math import gcd
    for fragment in (r'\Theta(qt)=-t^{-1}\Theta(t)',r'$-c^2E_P+cE_{cP}$',
                     r'$v_p(i)\le (i-2)n+v_p(2)$',r'\exp^*_{Y_m}(\alpha_m)=-p^{-2m} f_m',
                     r"h=\ord_Q(g)=-\frac{(c^2-1)(N'-1)}{2N'}"):
        check(fragment in source,'local symbol: '+fragment)
    deg=60
    def theta_log(N,v,rho):
        # D_t log Theta at t=rho*u^v, without reducing v mod N.
        a=[F(0)]*(deg+1)
        def factor(idx,sign):
            # sign times -x/(1-x), x=rho*u^idx. For negative idx invert x.
            if idx<0:
                a[0]+=sign
                idx=-idx
                sign=-sign
            if idx==0:
                check(rho==-1,'nonsingular point')
                a[0]+=F(sign,2)
            else:
                for i in range(idx,deg+1,idx):
                    a[i]-=sign*rho**(i//idx)
        factor(v,1)
        for h in range(1,(deg+v)//N+1):
            factor(h*N+v,1)
            factor(h*N-v,-1)
        return a
    def eisenstein(N,v,rho):
        # Cotangent expansion for representative 0<=v<N, using divisors.
        check(0<=v<N and (v or rho==-1),'mark')
        a=[F(1,2)-F(v,N) if v else F(0)]
        for i in range(1,deg+1):
            a.append(sum(rho**(i//d)*(int(d%N==v)-int((-d)%N==v))
                         for d in range(1,i+1) if i%d==0))
        return a
    samples=nonzero=0
    for N in (4,5,6,7,8,12,15):
        for c in (5,7,11,1+6*N):
            if gcd(c,N)>1:
                continue
            for v in range(N):
                for rho in (-1,1):
                    if not v and rho==1:
                        continue
                    d=theta_log(N,v,rho)
                    dc=theta_log(N,c*v,rho**c)
                    x=eisenstein(N,v,rho)
                    xc=eisenstein(N,(c*v)%N,rho**c)
                    derivative=[c*c*y-c*z for y,z in zip(d,dc)]
                    derivative[0]-=F(c*(c-1),2)
                    product=[-c*c*y+c*z for y,z in zip(x,xc)]
                    check(derivative==product,'derivative with sign')
                    if c==1+6*N:
                        check([y/F(c*c-c) for y in derivative]==[-y for y in x],'fixed mark')
                    samples+=1
                    nonzero+=int(any(product))
    print('Weight one: theta vs divisor coefficients through u^%d:' % deg,samples,
          'including',nonzero,'nonzero series (rho=+1,-1)')
    orders=0
    for N in range(3,103):
        for c in (1+6*N,1+12*N):
            def ord_q(x):
                B2=lambda u:u*u-u+F(1,6)
                return N*(c*c*B2(x)-B2(c*x%1))/2
            h=ord_q(F(1,N))-ord_q(F(0))
            check(h==-F((c*c-1)*(N-1),2*N) and h.denominator==1 and h<0,'cusp order')
            orders+=1
    print('Cusp orders for N=3..102, c=1+6N,1+12N:',orders)
    def vp(m,p):
        value=0
        while m and m%p==0:
            value+=1
            m//=p
        return value
    count=odd=0
    for p in (2,3,5,7,11):
        for n in range(1,7):
            for i in range(2,129):
                check(vp(i,p)<=(i-2)*n+vp(2,p),'valuation bound')
            for r in range(-11,12):
                delta=p**n*r
                log=sum(F((-1)**(i+1)*delta**i,i) for i in range(1,33))
                # Omitted i>=33 have i*n - v_p(i) >= i*n - i/2 > 2*n.
                d=(log-delta)/p**(2*n)
                check((2*d).denominator%p!=0,'doubled congruence')
                fail=d.denominator%p==0
                check(fail==(p==2 and bool(r%2)),'undoubled exception')
                if p==2 and n==1 and r==-1:
                    check(log.numerator%4==0 and log.denominator%2,'minus one')
                count+=1
                odd+=int(fail)
    print('Doubled logarithm congruences:',count,'undoubled failures (p=2):',odd)


def check_determinant(source):
    """Sections 17.2 and 17.3. Local cancellation and formal additive labels."""
    from collections import Counter
    from math import factorial,gcd,prod
    for needle in (r"\frac{P_{S_p}(V)}{P_{S_p}(V')}",
                   r'\frac{N^{-n}}{(n-1)!\,n!}',r'bv\equiv au\pmod A',
                   r'+cd\nu(cd)^{-1}\delta_{ac/d}',r'$(a_q^2-q)\nu(q)^2$',
                   r'$\xi(-1)=-\epsilon$',r'c\xi(c)^{-1}\nu(c)^{-1}'):
        check(needle in source,'local determinant: '+needle)
    primes=(2,3,5,7,11,13,17,19,23,29,31,389)
    local={}
    count=0
    for N in (32,389):
        for q in primes:
            # The singular cubic count at a bad prime also includes infinity.
            order=1+sum(1 for x in range(q) for y in range(q)
                        if (y*y-x*x*x+x if N==32 else y*y+y-x*x*x-x*x+2*x)%q==0)
            a=q+1-order
            if N%q==0:
                check((N==32 and a==0) or (N==389 and abs(a)==1),'bad reduction')
            else:
                check(a*a<=4*q,'good reduction')
            local[N,q]=a
        S={2,3,5,389}
        for n in range(2,17):
            def polynomial(q,z):
                return 1-local[N,q]*z+(q*z*z if N%q else 0)
            def P(T,dual):
                exponent=n-1 if dual else -n-1
                return prod(polynomial(q,F(q)**exponent) for q in T)
            scale=F(1,N**n*factorial(n-1)*factorial(n))
            ratio=scale*P(S,False)/P(S,True)
            for p in primes:
                Sp=S|{p}
                A=scale*P(Sp,False)/P(Sp,True)
                fixed=P(S,False)/P(Sp,False)
                power=P(Sp,True)/P(S,True)
                check(A*fixed*power==ratio,'condition/column correction')
                if p in S:
                    check(fixed==power==1,'no double omission')
                else:
                    check(fixed==1/polynomial(p,F(p)**(-n-1)) and
                          power==polynomial(p,F(p)**(n-1)),'local factors')
                count+=1
    print('Conductor 32 and 389: local determinant cancellations:',count,
          'n=2..16. Bad traces:',local[32,2],local[389,389])
    # Formal basis (delta index, argument of xi, argument of nu).
    # Compare the four translates before summing with the product after reindexing.
    c,d=193,577
    labels=opposite=wrong=0
    for A in (4,8,16,32,9,27,25,49,121):
        U=[a for a in range(1,A) if gcd(a,A)==1]
        check(gcd(c*d,A)==1 and (c-1)%192==(d-1)%192==0,'smoothers')
        def inv(x):return pow(x,-1,A)
        raw,reindexed=Counter(),Counter()
        for a in U:
            for u,x in [(1,c*c),(c,-c)]:
                for v,y in [(1,d*d),(d,-d)]:
                    b=a*u*inv(v)%A
                    check((b*v-a*u)%A==0,'mark quotient')
                    raw[b,a,inv(u*v)]+=x*y
            # xi(c)^-1 nu(c)^-1 and xi(d) nu(d)^-1
            for i,j,x in [(1,1,c*c),(inv(c),inv(c),-c)]:
                for k,l,y in [(1,1,d*d),(d,inv(d),-d)]:
                    reindexed[a,a*i*k%A,j*l%A]+=x*y
            labels+=1
            wrong+=int(a*c*inv(d)%A!=a)
            for q in primes:
                if gcd(q,A)==1:
                    check((a*q*inv(inv(q)))%A==a*q*q%A,'diagonal correction')
                    opposite+=int((a*inv(q*q))%A!=a*q*q%A)
        check(raw==reindexed,'weighted symbols')
    check(wrong and opposite,'distinct path labels')
    print('Formal symbols:',labels,'different simultaneous labels:',wrong,
          'different q^2 vs q^(-2) labels:',opposite)
    # Count E_* again over quadratic extensions, independently of the recurrence.
    for q in primes[1:-1]:
        r=next(k for k in range(2,q) if pow(k,(q-1)//2,q)==q-1)
        def mult(z,w):
            a,b=z
            x,y=w
            return ((a*x+r*b*y)%q,(a*y+b*x)%q)
        elements=[(a,b) for a in range(q) for b in range(q)]
        squares=Counter(mult(z,z) for z in elements)
        order=1
        for z in elements:
            x,y=mult(mult(z,z),z)
            order+=squares[(x-z[0])%q,(y-z[1])%q]
        a=local[32,q]
        trace2=q*q+1-order
        check((a*a+trace2)==2*(a*a-q),'second symmetric coefficient')
        check((a*a+trace2)!=2*(a*a+q),'wrong sign detected')
    print('Quadratic field point counts for E_* at',len(primes[1:-1]),
          'primes 3..31 distinguish a_q^2-q from a_q^2+q')


def check_twist_five(source):
    """Section 18. Elementary finite checks of the quadratic twist by 5."""
    from math import gcd
    for needle in (r'y^2=x^3-25x', r'w^2=du^4+(100/d)v^4',
                   r'[(u^2+25v^2)^2:4uv(u^2-25v^2)]',
                   r'\log720-\tfrac13\log2500',r'(-4,6)'):
        check(needle in source,'twist: '+needle)
    # Class number input. (2/pi)^2*20 < 9 and 2 is not represented by x^2+5y^2.
    check(4*20 < 9*3**2 and all(x*x+5*y*y!=2
          for x in range(-2,3) for y in range(-1,2)), 'imaginary quadratic bound')
    def count(n,p):
        return 1+sum((y*y-x**3+n*n*x)%p == 0 for x in range(p) for y in range(p))
    check(count(1,5)==8 and count(5,3)==4, 'reduction orders')
    check(25**2==5**3+100*5 and 6**2==(-4)**3-25*(-4), 'two rational points')
    # At 5, d=2 requires the test modulo 125. Modulo 25 alone does not suffice.
    def squares(m):
        return {k*k%m for k in range(m)}
    def primitive(m):
        return ((u,v) for u in range(m) for v in range(m) if gcd(gcd(u,v),m)==1)
    def soluble(d,m):
        sq=squares(m)
        return [(u,v) for u,v in primitive(m) if (d*u**4+100//d*v**4)%m in sq]
    check(soluble(2,25) and not soluble(2,125), 'd=2 obstruction')
    check(not soluble(10,25), 'd=10 obstruction')
    check(soluble(5,125) and soluble(1,125), 'known classes')
    # At 5 a point over the singularity has x congruent to a root modulo 25.
    sq=squares(625)
    residues={x%25 for x in range(0,625,5) if (x**3-25*x)%625 in sq}
    check(residues=={0,5,20}, 'singular reduction')
    # For primitive (u,v) at p one coordinate can be normalized to 1.
    def duplication(u,v):
        return ((u*u+25*v*v)**2,4*u*v*(u*u-25*v*v))
    tested=0
    for p,e in ((2,2),(5,4)):
        m=p**(e+1)
        pairs=[(u,1) for u in range(m)]+[(1,v) for v in range(0,m,p)]
        common={gcd(m,gcd(*duplication(u,v))) for u,v in pairs}
        check(max(common)==p**e, 'common divisor at '+str(p))
        tested+=len(pairs)
    check(2**2*5**4==2500 and 32*5**2==800, 'gcd bound, conductor arithmetic')
    for m,bdiv in ((3,3),(8,4)):
        sq=squares(m)
        good=[b for a,b in primitive(m) if all((a*a+k*b*b)%m in sq for k in (-5,5))]
        check(good and all(b%bdiv==0 for b in good), 'denominator '+str(m))
    # Example x(2(-4,6)); logarithmic bound uses log(2) > 2/3 by the atanh series.
    a,b=41,12
    check(F(*duplication(-4,1))==F(a*a,b*b) and a*a-5*b*b==31**2
          and a*a+5*b*b==49**2 and 5*b*b==720,'square sample')
    check(720**3>2500*2**17 and F(17*2,3*12)>F(9,10),'height lower bound')
    check(800<(2*3*5)**2 and (F(10)*10/36)**2*5 < 9**2,'upper bound for odd square')
    print('Twist by 5: orders 8 and 4; obstructions d=2 mod 125, d=10 mod 25;',
          'x mod 25', sorted(residues), 'duplication classes',tested,
          'height > 9/10, odd square < 9')


def check_gaussian(source):
    """Section 18.5. Gaussian integer calculations, (u,v) stands for ut-v."""
    from math import factorial,isqrt
    D=(5,10)
    def mul(a,b):
        x,y=a
        z,w=b
        return x*z-y*w,x*w+y*z
    def sub(a,b):
        return a[0]-b[0],a[1]-b[1]
    def power(a,k):
        r=(1,0)
        for _ in range(k):
            r=mul(r,a)
        return r
    def norm(a):
        return a[0]**2+a[1]**2
    s=(1,1)
    check(mul(power((1,2),2),(1,-2))==D,'factor D')
    check(power(s,4)==(-4,0),'fourth power')
    for z in (D,(5,-10)):
        check(power(sub(z,(-25,0)),2)==mul((-4,0),mul(z,sub(z,(25,0)))),
              'duplication relation')
        check(mul(z,power(sub(z,(25,0)),2))==mul((-4,0),power(z,3)), 'fourth power of y')
    # w^2+s w=5-3i, T=i+s w; valuations at s above 2 are v_2 of the norm.
    c=(5,-3)
    check(mul(power(s,2),c)==sub(D,(-1,0)) and power(s,2)==(0,2), 'w relation')
    check(norm(c)%4==2 and norm(sub(power(s,2),mul((-4,0),c)))%8==4,'Eisenstein data')
    check(sub(c,(-1,1))==(6,-4) and sub((2,0),mul((2,0),s))==(0,-2),'second polynomial')
    check(norm((6,-4))%4==norm((0,-2))%4==0,'divisibility by s^2')
    # Square the upper bound, inserting the rational lower bound pi > 223/71.
    sq=(F(4*71,223)**4*F(factorial(8),8**8))**2*2**16*5**5
    check(sq<91**2,'Minkowski bound')
    # Split primes have the two roots of -1. At inert p use F_p[i], norm p^2.
    split=[]
    tested=0
    inert={}
    for p in range(3,91,2):
        if p==5 or any(p%j==0 for j in range(2,isqrt(p)+1)):
            continue
        roots=[r for r in range(p) if (r*r+1)%p==0]
        if not roots and p*p<91:
            inert[p]=tuple(x%p for x in power(D,(p*p-1)//4))
            tested+=1
        for r in roots:
            tested+=1
            z=(D[0]+D[1]*r)%p
            if pow(z,(p-1)//4,p)==1:
                split.append((p,r))
                check(sum(pow(x,4,p)==z for x in range(p))==4, 'four distinct roots')
    check(inert=={3:(0,1),7:(0,6)}, 'inert tests')
    rows=[
        (13, 5,(1,0),(1, 2),100*13,r'13&5&t-1-2i&100\cdot13'),
        (17,13,(1,0),(1,-2),20*17, r'17&13&t-1+2i&20\cdot17'),
        (29,17,(1,0),(1, 0),4*29,  r'29&17&t-1&4\cdot29'),
        (89,34,(2,1),(0,-1),4*13*17*89,r'89&34&(2+i)t+i&4\cdot13\cdot17\cdot89')]
    check(split==[row[:2] for row in rows], 'complete splitting list')
    for p,r,u,v,n,line in rows:
        check(line in source,'norm table '+str(p))
        z=sub(power(v,4),mul(D,power(u,4)))
        check(norm(z)==n and n%p==0 and n%(p*p)!=0 and (z[0]+r*z[1])%p==0,
              'norm and prime '+str(p))
    print('Gaussian residue fields tested:',tested,'inert powers i and -i, split:',split,
          'absolute norms:',[row[4] for row in rows])


def check_dirichlet(source):
    """Section 19. Normalized Dirichlet values on a finite list of weights."""
    from math import comb,factorial,prod
    for needle in (r'\zeta(2)/(2\pi)^2=1/24', r'1/32', r'D_\infty(Y_t)=(2\pi)^t',
                   r'm_2(Y_2)=-5+', r'v_2(1-q^{-2})', r'(1+\psi(c)c)/2'):
        check(needle in source, 'Dirichlet: '+needle)
    # Rational enclosures of pi from Machin's formula with alternating remainders.
    def atan_inv(d):
        def partial(n):
            return sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n))
        return partial(30),partial(31)
    lo,hi=atan_inv(5)
    u,v=atan_inv(239)
    pi_lo,pi_hi=16*lo-4*v,16*hi-4*u
    check(F(223,71)<pi_lo<pi_hi<F(22,7),'pi enclosure')
    B=[F(1)]
    for n in range(1,19):
        B.append(-sum(comb(n+1,k)*B[k] for k in range(n))/F(n+1))
    def vp(x,p):
        check(x!=0,'valuation of zero')
        a,b=x.numerator,x.denominator
        c=0
        while a%p==0:
            a//=p
            c+=1
        while b%p==0:
            b//=p
            c-=1
        return c
    primes=(2,3,5,7,11,13)
    normalized={}
    values=0
    S2=0
    for t in range(2,19):
        def chi(n):
            return (0,1,0,-1)[n%4] if t%2 else 1
        # Bernoulli polynomial at x=0 for zeta, x=1/4 for beta.
        x=F(1,4) if t%2 else F(0)
        bt=sum(comb(t,k)*B[k]*x**(t-k) for k in range(t+1))
        z=F((-1)**(1+t//2),2*factorial(t))*bt
        normalized[t]=z
        # Independent interval from 128 terms, bounding the absolute tail by an integral.
        N=128
        val=sum(F(chi(n),n**t) for n in range(1,N+1))
        tail=F(1,(t-1)*N**(t-1))
        check(0<val-tail<z*(2*pi_lo)**t<z*(2*pi_hi)**t<val+tail,'special value '+str(t))
        check(chi(2)==(0 if t%2 else 1),'primitive character at 2')
        for mask in range(1,1<<len(primes),2):
            S=[p for j,p in enumerate(primes) if mask&(1<<j)]
            factors=[1-F(chi(p),p**t) for p in S]
            adjusted=z*prod(factors)
            check(adjusted>0,'positivity')
            for ell in primes:
                check(vp(adjusted,ell)==vp(z,ell)+sum(vp(f,ell) for f in factors),
                      'local exponents')
            if t==2:
                check(vp(adjusted,2)==-5+sum(vp(1-F(1,q*q),2) for q in S if q!=2),
                      'two-part of Y_2')
                S2+=1
            values+=1
    check(normalized[2]==F(1,24) and F(3,4)*normalized[2]==F(1,32)
          and normalized[3]==F(1,256),'initial zeta and beta')
    print('Dirichlet: 17 value intervals, t=2..18, ratios 1/24 and 1/256,',
          'omission sets with weights',values,'m_2(Y_2) cases',S2,'first ratio 1/32')


def check_cubic(source):
    """Section 20. Cubic identities, unit tests, Weierstrass data and local factors."""
    from itertools import product
    from math import gcd
    for needle in (r'\theta^3+2\theta^2-8\theta+2=0', r'1+2\theta^2-4\theta',
                   r'13+2\theta=(1-\theta/2)(2\theta^2+7\theta-6)^2',
                   r'\operatorname{diag}(-1/4,1/2)',r'1/9 & 2/5',r'1-2t+3t^2'):
        check(needle in source,'cubic field: '+needle)
    def cubic(a,b,c,x):
        return x**3+a*x*x+b*x+c
    def disc(a,b,c):
        return a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    def g(x):
        return cubic(2,-8,2,x)
    check(disc(2,-8,2)==4*389 and F(2,9)**2*4*389 < 9**2, 'cubic bound')
    check(all(g(a)*g(b)<0 for a,b in ((-5,-4),(0,1),(1,2))), 'real root intervals')
    check(abs(g(0))==2 and abs(g(1))==3,'prime ideal norms')
    check(all((g(t)-(t-1)*(t*t+1))%3==0 for t in range(3)), 'mod 3')
    check(all(g(t)%p for p in (5,7) for t in range(p)),'no roots')
    def mul(a,b):
        out=[0]*5
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]+=x*y
        for i in (4,3):
            for j,h in enumerate((-2,8,-2)):
                out[i-3+j]+=h*out[i]
        return tuple(out[:3])
    def norm(a):
        cols=[mul(a,b) for b in ((1,0,0),(0,1,0),(0,0,1))]
        (x,y,z),(u,v,w),(h,k,l)=cols
        return x*(v*l-w*k)+y*(w*h-u*l)+z*(u*k-v*h)
    a=(1,F(-1,2),0)
    u=(1,-4,2)
    v=(-6,7,2)
    check(mul(a,(0,0,1))==u and norm(u)==1,'unit from Q')
    check(mul(a,mul(v,v))==(13,2,0) and norm((13,2,0))==33**2, 'class on F1')
    check(norm((5,1,0))==33 and 33%8==1,'local point on F0')
    # Coefficients modulo 4 give all residues modulo theta^6 since v_theta(2)=3.
    # Mod theta^2, 2=0 and theta is nonzero. Test all unit-square representatives.
    units=[x for x in product(range(4),repeat=3) if x[0]%2]
    def residue(x):
        return tuple(a%4 for a in x)
    sq={residue(mul(x,x)) for x in units}
    check(residue(u) not in sq and residue((5,1,0)) not in sq,'dyadic nonsquares')
    check(residue((5,1,0)) not in {residue(mul(u,x)) for x in sq},'different dyadic classes')
    check(all(x[0]%2==1 and x[1]%2==0 for x in sq),'unit squares mod theta^2')
    # Complete the square on E and compare cubic coefficients, retaining the scale.
    eqs=((1,-2,F(1,4)),(-2,-8,-2),(-4,-32,-16))
    for d,abc in zip((1,-2,-4),eqs):
        check(abc==(d,-2*d*d,F(d**3,4)) and 16*disc(*abc)==d**6*389,'twist discriminant')
    check(16*(1+3*2)==112 and gcd(112,389)==1, 'c4')
    check(cubic(*eqs[0],0)==cubic(*eqs[0],1)==F(1,4)
          and cubic(*eqs[1],5)==33 and cubic(*eqs[2],13)==33**2,'displayed points')
    # For maps (x,y) -> (h*x,k*y), compare k^2 and (h/k)^2 on both factors.
    det2=1
    for src,h,k2,ratio in ((eqs[0],-4,-64,F(-1,4)),(eqs[1],2,8,F(1,2))):
        check(all(cubic(*eqs[2],h*x)==k2*cubic(*src,x) for x in range(4)), 'cubic pullback')
        check(F(h*h,k2)==ratio,'differential square')
        det2*=ratio
    check(det2==F(-1,8) and abs(det2)*8==1,'volume cancellation')
    t=F(1,3)
    check(((1-2*t+3*t*t)/(1+2*t+3*t*t))**2==F(1,9) and F(2,5)==1/(1+2*F(1,2)+F(1,2)),
          'local quotient')
    print('Cubic field: discriminant 1556, norm identities (1, 1089, 33),',
          len(units),'unit residues,',len(sq),'squares mod theta^6;',
          'det(J)^2',det2,'local quotient 1/9 and 2/5')


def check_log_series(source):
    """Section 21. Finite formal products test signs and multiplicity factors only."""
    for needle in (r'(\gamma-\log A_N)',r'w_E=(-1)^r',
                   r'\frac{(-1)^{n-1}}{n}S_n(E)',r'-\frac{\zeta(2n)}{2n}'):
        check(needle in source,'logarithmic coefficients: '+needle)
    # Use synthetic noncentral ordinates. Exponential prefactors affect only degree 1.
    trials=0
    for zeros in ((F(1,3),F(3,2)), (F(5),F(5),F(7,2)), (F(1),)*4+(F(6),)):
        for cutoff in (4,9,24):
            p=[F(1)]+[F(0)]*20
            def factor(step,v):
                for k in range(20,step-1,-1):
                    p[k]+=p[k-step]*v
            for t in zeros:
                factor(2,t**-2)
            check(all(c==0 for c in p[1::2]) and all(p[2*i]>0 for i in range(len(zeros)+1)),
                  'even product')
            for j in range(1,cutoff+1):
                factor(1,F(1,j))
            # Compute log coefficients from p'=p(log p)' without expanding log(1+x).
            c=[F(0)]
            for i in range(1,21):
                c.append(p[i]-sum((j*c[j]*p[i-j] for j in range(1,i)),F(0))/i)
                if i>1:
                    expected=(-1)**(i+1)*sum(F(1,k**i) for k in range(1,cutoff+1))/i
                    if i%2==0:
                        n=i//2
                        expected+=F((-1)**(n-1),n)*sum(t**(-2*n) for t in zeros)
                    check(c[i]==expected,'formal log coefficient '+str(i))
                    trials+=1
    print('Finite formal products: logarithmic coefficients, degrees 2..20:',trials)


def check_ordinary(source):
    """Reproduce the set of primes only, not the Selmer results of Stein and Wuthrich."""
    from math import isqrt
    check(r'48\,859' in source and r'16\,231' in source,'Stein-Wuthrich bounds')
    bad_or_supersingular=[]
    ordinary=0
    test=[]
    for p in range(3,48859,2):
        if any(p%k==0 for k in range(3,isqrt(p)+1,2)):
            continue
        if p==389:
            bad_or_supersingular.append(p)
            continue
        # E: y^2+y=x^3+x^2-2x. Count the roots of y^2+y=a for every a.
        freq=bytearray(p)
        for y in range(p):
            freq[y*(y+1)%p]+=1
        points=1+sum(freq[x*(x-1)*(x+2)%p] for x in range(p))
        a=p+1-points
        check(a*a<4*p,'Hasse at '+str(p))
        if a%p==0:
            bad_or_supersingular.append(p)
        else:
            ordinary+=1
        if p==16231:
            test.append((a,points))
    check(bad_or_supersingular==[107,389,599,1049,2957,6661,8263,9397,9551,14633,15101,
              28591,30671,30869,31799,34781,36263,45161],'Stein-Wuthrich prime list')
    check(ordinary==5005 and test==[(128,16104)],'exceptional ordinary prime')
    print('389a1: odd bad or supersingular below 48859:',bad_or_supersingular)
    print('Odd good ordinary:',ordinary,'16231 (trace, order):',test)


def log_bounds(x,terms=6):
    """Enclose log of a rational >=1 by the series in Section 22."""
    x=F(x)
    check(x>=1 and terms>=1,'log arguments')
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if (1<<k)>x:
        k-=1
    def unit(u):
        check(1<=u<=2,'log normalization')
        v=F(u-1,u+1)
        lo=2*sum(v**(2*i+1)/(2*i+1) for i in range(terms))
        return lo,lo+2*v**(2*terms+1)/((2*terms+1)*(1-v*v))
    a,b=unit(F(2))
    c,d=unit(x/(1<<k))
    return k*a+c,k*b+d


def decimal_out(x,places=6,upper=False):
    """Outward decimal rounding, including negative endpoints."""
    scaled=F(x)*10**places
    n=-((-scaled)//1) if upper else scaled//1
    return ('-' if n<0 else '')+str(abs(n)//10**places)+'.'+str(abs(n)%10**places).zfill(places)


def check_heights(source):
    """Section 22. Use the printed two doublings and six-term logarithm bound."""
    from math import factorial,gcd
    import re
    compact=re.sub(r'\s+','',source)
    for line in (r'A^4+4A^2D^2-2AD^3+3D^4', r'D(4A^3+4A^2D-8AD^2+D^3)',
                 r'\frac{2v^{13}}{13(1-v^2)}',r'\Reg_E>0.147',r'25<U<25.2'):
        check(line in compact,'height bound: '+line)
    def dup(a,d):
        A=a**4+4*a*a*d*d-2*a*d**3+3*d**4
        D=d*(4*a**3+4*a*a*d-8*a*d*d+d**3)
        check(A-(a*a+F(4,3)*d*d)**2==d*d*(F(4,3)*(a-F(3,4)*d)**2+F(17,36)*d*d),
              'lower bound identity')
        check(max(abs(A),abs(D))<=17*max(abs(a),abs(d))**4,'upper bound')
        return A,D
    for a in range(-8,9):
        for d in range(9):
            dup(a,d)
    rows=[('P',0,114,121,'0.324','0.36'),('Q',1,1431,961,'0.468','0.52'),
          ('P-Q',-1,47503,16641,'0.677','0.74')]
    intervals=[]
    for name,x,A,D,left,right in rows:
        check(f'{name}&{x}&{A}/{D}&({left},\\,{right})' in compact,'table '+name)
        a,d=x,1
        for _ in range(2):
            a,d=dup(a,d)
            check(gcd(a,d)==1,'primitive doubling '+name)
        check((a,d)==(A,D),'x(4T)')
        lo=log_bounds(A*A+F(4,3)*D*D)[0]/32
        hi=(log_bounds(max(A,D))[1]+log_bounds(17)[1]/3)/16
        check(F(left)<lo<hi<F(right),'rounding '+name)
        intervals.append((F(left),F(right)))
        print('H('+name+') in',decimal_out(lo),decimal_out(hi,upper=True),'x(4T)',F(A,D))
    for i in range(3):
        check(intervals[i][1]<sum(v[0] for j,v in enumerate(intervals) if i!=j),'box monotonicity')
    h,k,l=(p[0] for p in intervals)
    low=h*k-(h+k-l)**2/4
    check(low>F('0.147') and max(b for _,b in intervals[:2])<log_bounds(2)[0],
          'Gram bound and covering')
    small=[a for d in range(1,3) for a in range(-2,3) if a*a+F(4,3)*d*d<4]
    check(small==[-1,0,1] and [4*(x**3+x*x-2*x)+1 for x in small]==[9,1,1],
          'saturation candidates')
    pi_lo,pi_hi=F(223,71),F(22,7)
    e_lo=sum(F(1,factorial(k)) for k in range(7))
    check(2*pi_lo**2>F('4.4')**2,'real period')
    bound=389/(4*pi_lo**2*e_lo*F('4.4')*F('0.147'))
    check(bound<9,'odd square bound')
    print('Gram at lower corner',low,'order bound below',decimal_out(bound,upper=True))
    def f(x,j):
        return x**3-2**(j+1)*x*x-2**(2*j+3)*x-2**(3*j+1)
    for x in range(0,64,2):
        check(f(x,0)%4==2 and (f(x,1)%16==8 if x%4==2 else f(x,1)%64==48),
              'singular reduction of the twists')
    def count(j,p):
        return 1+sum((y*y-f(x,j))%p==0 for y in range(p) for x in range(p))
    counts=[[count(i,p) for p in (23,67)] for i in (0,1)]
    check(counts==[[20,73],[20,63]] and all(gcd(*v)==1 for v in counts),'twist torsion data')
    check(log_bounds(13)[1]+log_bounds(17)[1]/3<4*log_bounds(4)[0],'generator bound')
    check(pi_lo**2/3>F(3,2)**2 and 2*pi_lo**2/3>F(5,2)**2,'twist period lower bounds')
    Uhi=F('25.2')
    check(25**2*pi_hi**2<16*389<Uhi**2*pi_lo**2,'conductor scale')
    check(4-count(0,3)==-2 and 1-F(3,25)>F(7,8),'third coefficient')
    check((Uhi-F(10,3)*F(7,8))/F(5,2)<9 and Uhi/2/(F(3,2)*log_bounds(4)[0])<9,
          'two twist bounds')
    print('Twist counts at 23,67:',counts,'upper bounds <9 for both')


def check_count_table(source):
    """Section 23.3. Recompute the three finite enclosures on a 10^-40 grid."""
    from functools import lru_cache
    from math import factorial,comb,prod,isqrt
    import re
    source=re.sub(r'\s+','',source)
    scale=10**40
    def rd(x):
        return F((x*scale)//1,scale)
    class Ball:
        def __init__(self,left,right=None):
            if isinstance(left,Ball):
                self.lo,self.hi=left.lo,left.hi
                return
            right=left if right is None else right
            check(type(left) in (int,F) and type(right) in (int,F) and left<=right,'interval')
            self.lo=rd(left)
            self.hi=-rd(-right)
        def __add__(self,y):
            y=Ball(y)
            return Ball(self.lo+y.lo,self.hi+y.hi)
        __radd__=__add__
        def __neg__(self):
            return Ball(-self.hi,-self.lo)
        def __sub__(self,y):
            return self+(-y)
        def __rsub__(self,y):
            return y+(-self)
        def __mul__(self,y):
            y=Ball(y)
            ends=[x*z for x in (self.lo,self.hi) for z in (y.lo,y.hi)]
            return Ball(min(ends),max(ends))
        __rmul__=__mul__
        def __truediv__(self,y):
            y=Ball(y)
            check(y.lo*y.hi>0,'zero denominator')
            return self*Ball(1/y.hi,1/y.lo)
        def text(self,places=8):
            return '['+decimal_out(self.lo,places)+', '+decimal_out(self.hi,places,True)+']'
    def root_up(x,n):
        check(x>=0 and n>0,'root')
        if not x:
            return F(0)
        a,b=0,scale
        bound=x.numerator*scale**n
        while b**n*x.denominator<bound:
            b*=2
        while b-a>1:
            c=(a+b)//2
            if c**n*x.denominator>=bound:
                b=c
            else:
                a=c
        check((b-1)**n*x.denominator<bound<=b**n*x.denominator,'directed root')
        return F(b,scale)
    @lru_cache(None)
    def logq(x):
        check(x>0,'positive logarithm argument')
        if x<1:
            return -logq(1/F(x))
        return Ball(*log_bounds(x,50))
    def atan32(q):
        s=sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(32))
        return Ball(s,s+F(1,65*q**65))
    pi=16*atan32(5)-4*atan32(239)
    logA=logq(389)/2-logq(2)-Ball(logq(pi.lo).lo,logq(pi.hi).hi)
    B=[F(1)]
    for m in range(1,17):
        B.append(-sum(comb(m+1,j)*B[j] for j in range(m))/F(m+1))
    check(B[16]==F(-3617,510),'Bernoulli number')
    M=64
    corr=[B[2*k]/(2*k*M**(2*k)) for k in range(1,9)]
    gamma=sum(F(1,j) for j in range(1,M+1))-logq(M)-F(1,2*M)+sum(corr)
    gamma+=Ball(-abs(corr[-1]),abs(corr[-1]))
    def tail_power(a,j):
        # Euler-Maclaurin at 64, with the absolute B_16 term as remainder bound.
        s=sum(F(1,b**j) for b in range(a+1,M))+F(1,(j-1)*M**(j-1))+F(1,2*M**j)
        for k in range(1,9):
            term=B[2*k]*prod(range(j,j+2*k-1))/(factorial(2*k)*M**(j+2*k-1))
            s+=term
        return Ball(s-abs(term),s+abs(term))
    def series(y,n):
        a=[Ball(1)]
        for j in range(1,n+1):
            a.append(a[-1]*y/j)
        return a
    def primes(X):
        return [p for p in range(2,X+1) if all(p%k for k in range(2,isqrt(p)+1))]
    @lru_cache(None)
    def count(p):
        freq=[0]*p
        for y in range(p):
            freq[(y*y+y)%p]+=1
        d=1+sum(freq[(x**3+x*x-2*x)%p] for x in range(p))
        if p==389:
            # One singular point belongs to the plane cubic, not to its smooth locus.
            check(sum(1 for x in range(p) for y in range(p) if (2*y+1)%p==0 and
                      (3*x*x+2*x-2)%p==0 and (y*y+y-x**3-x*x+2*x)%p==0)==1,
                  'singular count')
            d-=1
        return d
    def data(mode,X):
        # mode 0 = no known counts, mode 1 = only p=2, mode 2 = every p<=601.
        for p in primes(X):
            if mode==1 and p!=2:
                continue
            known=bool(mode)
            if known:
                trace=p+int(p!=389)-count(p)
                prev,tr=2,trace
            k,q=1,p
            while q<=X:
                if known:
                    check(abs(tr)<=isqrt(4*q),'trace at '+str(q))
                    b=Ball(F(tr,k*q))
                    prev,tr=tr,trace*tr-(p*prev if p!=389 else 0)
                else:
                    m=F(isqrt(4*q),k*q)
                    b=Ball(-m,m)
                yield q,b
                k,q=k+1,p*q
        if mode==1:
            for q in range(3,X+1,2):
                m=F(isqrt(4*q),q)
                yield q,Ball(-m,m)
    def w(j,k):
        if k==0:
            return F(j==0)
        return F(k*comb(2*j-k-1,j-1),j*2**(2*j-k))
    # Check Lagrange inversion by composition of the series for 1-sqrt(1-u).
    a0=[F(0)]+[w(i,1) for i in range(1,21)]
    b0=[F(1)]+[F(0)]*20
    for k in range(1,21):
        b0=[sum(a0[i]*b0[j-i] for i in range(j+1)) for j in range(21)]
        for j in range(k,21):
            check(w(j,k)==b0[j],'Lagrange coefficient')
            if k==2:
                check(b0[j]==2*a0[j],'u=w(2-w)')
    check(2*a0[1]==1,'linear term')
    def dot(coeff,values):
        return sum(c*v for c,v in zip(coeff,values))
    def exp1(x):
        if x<0:
            return Ball(1)/exp1(-x)
        check(x<=1,'exp argument')
        s=sum(x**j/factorial(j) for j in range(65))
        return Ball(s,s+2*x**65/factorial(65))
    rows=[(4,4,12,'2.811','.798','.520','1.240'),
          (3,3,16,'2.733','.716','.537','1.290'),
          (5,20,601,'2.009','.760','.75908','.75973')]
    for mode,(a,n,X,rmax,rhomax,left,right) in enumerate(rows):
        check(f'&{a}&{n}&{X}&{rmax}&{rhomax}&({left},{right})' in source,'table values')
        H=sum(F(1,k) for k in range(1,a+1))
        arch=[a*logA+logq(factorial(a)),-a*(logA+H-gamma)]
        arch.extend(F(a**j,j)*tail_power(a,j) for j in range(2,n+1))
        # Integrate the tail by parts. Use a directed square root for X^(1/2-a).
        check((F(2*a+1,2)*logq(X)).lo>=n,'tail monotonicity')
        d=F(2*a-1,2)
        t=series(d*logq(X),n)
        tail=[(2*root_up(F(X),2)/(X**a*d)*(a/d)**j*sum(t[:j+1])).hi for j in range(n+1)]
        base=[val+Ball(-err,err) for val,err in zip(arch,tail)]
        h=list(base)
        factors=[]
        for q,b in data(mode,X):
            term=[v/q**a for v in series(a*logq(q),n)]
            factors.append((term,b))
            h=[y+x*b for y,x in zip(h,term)]
        g=[sum(w(j,k)*h[k] for k in range(j+1)) for j in range(n+1)]
        rank=-2*n*g[n]
        check(rank.hi<F(rmax)<3,'rank '+rank.text())
        # Only from here on assume r=2.
        v=[None]
        for j in range(1,n+1):
            u=-j*g[j]-1
            v.append(Ball(max(0,u.lo),u.hi))
        rho=root_up(v[n].hi,n)
        check(rho<F(rhomax)<1,'rho '+str(rho))
        T=g[0]-2*logq(a)-sum(v[j]/j for j in range(1,n+1))
        err=v[n].hi/(n+1)*rho/(1-rho)
        lower,upper=T.lo-err,T.hi
        if mode==0:
            # Accumulate all terms for one prime power before applying the unknown trace.
            c=(1,1,F(1,3),7,-11)
            weights=[sum(c[j]*w(j,k) for j in range(k,5)) for k in range(5)]
            check(weights==[1,F(211,384),F(19,192),F(-5,32),F(-11,16)],'combined weights')
            combined=sum(b*dot(weights,y) for y,b in factors)
            other=F(3,4)-2*logq(a)+dot(weights,base)
            print('First row combined contributions:',combined.text(),other.text())
            check(combined.hi<F('.3187') and other.hi<F('-.1076'),'combined error')
            upper=min(upper,(combined+other).hi)
        # Compare logarithms as well as enclosing L_* directly.
        check(logq(F(left)).hi<lower<=upper<logq(F(right)).lo,'log L enclosure '+str(mode))
        value=Ball(exp1(lower).lo,exp1(upper).hi)
        check(F(left)<value.lo<=value.hi<F(right),'coefficient '+value.text())
        print('Row',mode+1,'(a,n,X)',(a,n,X),'rank upper',decimal_out(rank.hi,8,True),
              'rho upper',decimal_out(rho,8,True),'coefficient',value.text())
    check(len(primes(601))==110 and count(2)==5,'number of counts')
    check(count(389)==388,'bad local factor')
    check(5*logq(602).lo>32,'cutoff')
    def product_log(n):
        s=Ball(0)
        for p in primes(601):
            y=5*logq(p)
            if y.hi<=8*n:
                s+=logq(F(count(p),p))*sum(series(y,n))/p**5
            else:
                check(y.lo>8*n,'ambiguous cutoff')
        return s
    rounded=4*(product_log(4)-product_log(3))
    check(F('1.32')<rounded.lo<=rounded.hi<F('1.33'),'rounding rule at finite cutoff')
    print('110 primes through 601; count(389)',count(389),'finite rounding statistic',rounded.text(12))


def check_triangle(source):
    """Section 23.4. The Tunnell coefficient, twist factors and rational triangle."""
    from math import gcd,isqrt
    from itertools import product
    for line in (r'x^2+4y^2+8z^2=2329',r'P=(-2,48)',r'Q=(-16,120)',
                 r'P+Q+(34,0),Q+(0,0)',r'x(2P)=(145/12)^2',r'64\cdot17^2'):
        check(line in source,'congruent number: '+line)
    check(F(17,6)*24/2==34 and 17**2+144**2==145**2,'triangle')
    check(34*137==4658 and 137%8==137%17==1 and 57**2%389==137,'splitting')
    def parity_count(m):
        ans=[0,0]
        for y in range(-isqrt(m//4),isqrt(m//4)+1):
            for z in range(-isqrt(m//8),isqrt(m//8)+1):
                x2=m-4*y*y-8*z*z
                if x2>=0 and isqrt(x2)**2==x2:
                    ans[z%2]+=sum(x%4==1 for x in {isqrt(x2),-isqrt(x2)})
        return ans
    m=2329
    even,odd=parity_count(m)
    check((even,odd)==(24,40) and m%8==1,'ternary count')
    # Independent q-series from Tunnell p. 323. theta_4 counts both signs for y!=0.
    coef=[0]*(m+1)
    coef[1]=1
    for step in (8,16):
        for shift in range(step,m+1,step):
            for i in range(m,shift-1,-1):
                coef[i]-=coef[i-shift]
    def b(r):
        return coef[r]+2*sum(coef[r-4*j*j] for j in range(1,isqrt(r//4)+1))
    check(b(m)==even-odd==-16 and b(17)==0 and parity_count(17)[0]==parity_count(17)[1],
          'eta product vs theta series')
    check(b(m)**2//4==64 and F(64*4**2,4**3)==16,'period ratios')
    for n,ps in ((34,[17]),(4658,[17,137])):
        for p in (3,7):
            check(1+sum((y*y-x**3+n*n*x)%p==0 for x,y in product(range(p),repeat=2))==p+1,
                  'torsion bound')
        for p in ps:
            check(len({0,(n//p)%p,(-n//p)%p})==3, 'three distinct roots')
            check(all(pow(r,(p-1)//2,p)==1 for r in [-1,2]+[z for z in ps if z!=p]),
                  'square residues')
        check((5**3-n*n*5)%8==1 and all(p%8==1 for p in ps),'dyadic input')
        check(all((x+2)**3-4*(x+2)==x**3+6*x*x+8*x for x in range(4)),
              'translated cubic')
        check([x for x in range(2) if (x*x+x)%2==0]==[0,1],'two simple roots')
    # The two displayed points give the square classes (17,1) and (1,17).
    check(48**2==(-2)**3+2*34**2 and 120**2==(-16)**3+16*34**2,'points')
    pq=F(120-48,-16+2)**2+18
    one=34*(pq+34)/(pq-34)
    two=F(34**2,16)
    check(one==17*F(31,8)**2 and one-34==F(119,8)**2,'first pair')
    check(two==F(17,2)**2 and two-34==17*F(3,2)**2,'second pair')
    legs=[]
    for u in range(2,13):
        for v in range(1,u):
            a=u*u+v*v
            if a<=145 and (2*u*v*(u*u-v*v))%17==0:
                legs.append((u,v,a))
    check(legs==[(9,8,145)] and 2*144*17==34*12**2,'minimal hypotenuse')
    for x,y,a,d in ((-2,48,145,12),(-16,120,353,60)):
        check(F(x*x+34*34,2*y)==F(a,d) and gcd(a,d)==1,'reduced square root')
        A=(a**4+34**2*d**4)**2
        D=4*a*a*d*d*(a**4-34**2*d**4)
        check(gcd(A,D)==1 and a**8<A<4*a**8 and A>34*D>0,'second doubling')
        check(all(isqrt(a*a+k*d*d)**2==a*a+k*d*d for k in (-34,34)),'two squares')
    check(log_bounds(145)[0]/2>F(7,3) and log_bounds(16**2+34**2)[1]/2
          +log_bounds(4)[1]/12<4,'height range')
    check(F(3,4)*F(7,3)**2>4 and F(68*71,223)<22 and F(16,34)>F(4,9)
          and F(22)/(F(2,3)*4)<9,'coefficient bounds')
    print('Tunnell: (even,odd)',(even,odd),'q^2329 and q^17',b(m),b(17),
          'minimal equality',legs,'two point classes and height bounds checked')


def check_extensions_and_twists(source):
    """Sections 24 and 25. Exact sign, weight and finite residue checks."""
    from math import gcd, isqrt
    for token in (r'\vartheta=-2\pi i',r'-a w_E N L(E,2)',r'1-2m\le1-2m_0',
                  r'T(a/D)W_{ND^2}',r'\tau_0(n)=\varphi(n)',
                  r'\tau_l(r)\tau_l(c)(r/c)(c/r)',r'X^{1/2+O(\eta)}Y^{3/2}'):
        check(token in source, 'extensions and twists: '+token)
    # Factor out pi^2. (-2i)^3 / (2i) = 4, with the minus sign in front.
    check(F((-2)**3*(-1),2)==4,'Tate sign')
    for j in range(1,11):
        for m in range(j+1,41):
            check(1-2*m < -(2*(j+1)-2) and (1-2*m)%2==1,'weight separation')
            d=2*m-1
            check(d+(d+1)==2*d+1 and -2*(m-1)-1==1-2*m,
                  'suspension degree and weight')
    def squarefree(d):
        return not any(d%(k*k)==0 for k in range(2,isqrt(abs(d))+1))
    def mul(x,y):
        a,b,c,d=x
        e,f,g,h=y
        return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
    def W(k):
        return 0,-1,k,0
    def T(x):
        return 1,x,0,1
    tests=0
    for N,M,d in [(11,88,89),(11,88,-87),(32,32,33),(32,32,-31),
                  (37,296,593),(37,296,-295)]:
        check(M%8==M%N==0 and d%M==1 and squarefree(d),'progression')
        D=abs(d)
        units={a for a in range(D) if gcd(a,D)==1}
        images=set()
        for a in units:
            b=(-pow(a*N,-1,D))%D
            images.add(b)
            H=((1+a*N*b)//D,a,N*b,D)
            check(H[0]*D-a*N*b==1 and H[2]%N==0,'Gamma0 matrix')
            A=mul(T(F(a,D)),W(N*D**2))
            B=mul(mul(H,W(N)),T(F(b,D)))
            check(A==tuple(D*x for x in B),'Fricke identity')
            tests+=1
        check(images==units,'permutation')
    # Jacobi values by enumerating each small prime field. For coprime
    # r and c the character coefficients are checked at every phase.
    def chi(x,n):
        acc=1
        for p in range(3,n+1,2):
            if n%p:
                continue
            sign=0 if x%p==0 else (1 if x%p in {j*j%p for j in range(1,p)} else -1)
            while n%p==0:
                n//=p
                acc*=sign
            if n==1:
                break
        return acc
    for n in range(1,150,2):
        tau=sum(chi(t,n) for t in range(n))
        check(tau==(sum(gcd(t,n)==1 for t in range(n)) if isqrt(n)**2==n else 0),
              'zero frequency')
    phases=0
    for r in range(3,22,2):
        for c in range(3,22,2):
            if gcd(r,c)>1:
                continue
            sign=chi(r,c)*chi(c,r)
            check(sign==(-1)**((r-1)*(c-1)//4),'reciprocity sign')
            coeff=[0]*(r*c)
            for a in range(r):
                for b in range(c):
                    coeff[(a*c+b*r)%(r*c)]+=sign*chi(a,r)*chi(b,c)
            check(coeff==[chi(t,r*c)for t in range(r*c)],'Gauss phases')
            phases+=r*c
    # Multiply the generating series for the even Hecke coefficients
    # by its denominator 1-(lambda^2-2)x+x^2, using rational traces.
    for trace in [F(-2),F(-3,2),F(-1),F(0),F(1,2),F(4,3),F(2)]:
        f=[F(1),trace]
        for _ in range(30):
            f.append(trace*f[-1]-f[-2])
        even=f[::2]
        for k in range(len(even)):
            coeff=even[k]-(trace*trace-2)*even[k-1] if k else even[0]
            coeff+=even[k-2] if k>=2 else 0
            check(coeff==int(k<=1),'even local series')
    check(F(1,2)+F(3,2)/6==F(3,4) and 1-F(1,6)/2==F(11,12),'error exponents')
    print('Period normalization, 6 twist examples, Fricke matrices',tests,
          'Gauss phases',phases,'75 zero frequencies, 7 even series')


def run():
    import argparse
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--database', action='store_true',
                   help='also check the pinned public allcurves database')
    a.add_argument('--source', type=Path)
    options = a.parse_args()
    src = options.source or Path(__file__).resolve().parents[2]/'original/0761/build/main.tex'
    sha = hashlib.sha256(src.read_bytes()).hexdigest()
    check(sha == 'aed04b659489a61b29f60468dd783f064006a3be8a8d4d2bfd4723ada09a34dd', 'English source')
    print('English main.tex SHA256',sha)
    cremona(options.database)
    check_tree(src.read_text(encoding='utf-8'))
    check_jets(src.read_text(encoding='utf-8'))
    check_guards(src.read_text(encoding='utf-8'))
    check_probe(src.read_text(encoding='utf-8'))
    check_regulator(src.read_text(encoding='utf-8'))
    check_moments(src.read_text(encoding='utf-8'))
    check_local_units(src.read_text(encoding='utf-8'))
    check_determinant(src.read_text(encoding='utf-8'))
    check_twist_five(src.read_text(encoding="utf-8"))
    check_gaussian(src.read_text(encoding='utf-8'))
    check_dirichlet(src.read_text(encoding='utf-8'))
    check_cubic(src.read_text(encoding='utf-8'))
    check_log_series(src.read_text(encoding='utf-8'))
    check_ordinary(src.read_text(encoding='utf-8'))
    check_heights(src.read_text(encoding='utf-8'))
    check_count_table(src.read_text(encoding='utf-8'))
    check_triangle(src.read_text(encoding='utf-8'))
    check_extensions_and_twists(src.read_text(encoding='utf-8'))
    print('Finite checks complete. Database check:', 'yes' if options.database else 'not requested')


if __name__ == '__main__':
    run()

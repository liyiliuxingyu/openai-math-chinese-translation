"""第 305 篇有限复算，不验证一般定理、极限或超滤论证。"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod, factorial


def subsets(A, k=1):
    L = list(A)
    for j in range(k,len(L)+1):
        yield from combinations(L,j)


def separation():
    # 按分离条件递推，检验非空子集和、积的注入性和交集。
    for q,R,D in product((1,2,5,7),(2,3),(1,2)):
        a = []
        for m in range(1,8):
            bound = R*(sum(a)+prod(a))**D
            x = (bound//q+1)*q
            assert x>bound and x%q==0
            a.append(x)
            sums = {sum(b) for b in subsets(a)}
            products = {prod(b) for b in subsets(a)}
            assert len(sums)==len(products)==2**m-1
            assert sums&products==set(a)
            assert len(sums|products)==2*(2**m-1)-m
    for q in range(1,65):
        assert [v for v in range(q) if (2*v-v)%q==0]==[0]
    print("第 1、2 节复算 112 组分离与互异性实例，核对 64 个模数下的剩余类步骤。")


def product_chain():
    # 固定已按基数齐次化的指标集。穷举 10 个非零基数的全部二染色。
    pairs = [(a,b) for a,b in combinations_with_replacement(range(1,6),2) if a+b<=5]
    count = 0
    x = [2,3,5,7,11,13,17,19,23,29]
    for c in product((0,1),repeat=10):
        def k(i):
            return c[i-1]
        found = [(2*a,2*b) for a,b in pairs if k(2*a)==k(2*b)==k(2*(a+b))]
        assert found
        for a,b in found:
            T = (tuple(range(a-1)),tuple(range(a-1,a+b-2)))
            pivots = a+b-2,a+b-1
            B = [set(t)|{i} for t,i in zip(T,pivots)]
            assert max(T[0])<min(T[1])<=max(T[1])<pivots[0]<pivots[1]
            assert not B[0]&B[1] and list(map(len,B))==[a,b]
            for J in subsets(range(2)):
                U = set().union(*(B[i] for i in J))
                assert prod(prod(x[j] for j in B[i]) for i in J)==prod(x[j] for j in U)
                assert k(len(U))==k(a)
            count += 1
    print("第 2 节复算 1024 个基数染色下的",count,"条有序乘积链。")


def forms():
    # 分离地检查式 (2.7)–(2.16) 所用的代数关系和有限求和。
    levels = (30,6,2)
    count = 0
    for x in product(range(1,6),repeat=3):
        vals = tuple(c*y for c,y in zip(levels,x))
        for J in subsets(range(3)):
            d = max(J)
            value = sum(F(levels[i],levels[d])*x[i] for i in J)
            assert value.denominator==1 and levels[d]*value==sum(vals[i] for i in J)
            assert value==x[d]+sum(F(levels[i],levels[d])*x[i] for i in J if i!=d)
            count += 1
    for m,C,K in product(range(2,6),(1,2,7),(1,3,9)):
        delta = F(1,17)
        tau = delta/(16*C)
        eta = min(delta/(8*C),delta*tau**(2**m)/(8*K))
        q = len(list(subsets(range(m),2)))
        assert q==2**m-m-1 and tau**q>=tau**(2**m)
        assert 3*C*tau<delta/4 and C*eta<delta/4 and K*eta<delta*tau**(2**m)/4
        assert (delta-C*(3*tau+eta))*tau**q-K*eta>0
    print("第 2 节复算",count,"个和形式及 36 组容许误差的正下界。")


def harmonic():
    # 用有理数计算点质量、平移和伸缩误差，含对数的上界以浮点数比较。
    from math import log
    def distance(a,b):
        return sum(abs(a.get(z,0)-b.get(z,0)) for z in a.keys()|b.keys())
    profiles = translations = residues = scales = 0
    for W,X in product((1,2,6,30),(4,8,16,32)):
        L = log(X)
        if L<=W/X:
            continue
        phi = sum(gcd(n,W)==1 for n in range(W))
        law = {n:F(1,n) for n in range(X,X*X) if gcd(n,W)==1}
        Z = sum(law.values())
        mu = {n:t/Z for n,t in law.items()}
        assert sum(mu.values())==1 and abs(float(Z)-phi*L/W)<=phi/X+1e-13
        profiles += 1
        for h in (0,W,-W,2*W,-3*W,X**2*W):
            t = distance({n+h:m for n,m in mu.items()},mu)
            assert t==2*sum(m for n,m in mu.items() if n<X+abs(h))
            assert t<=2 and float(t)<=2*abs(h)/(X*(L-W/X))+1e-13
            translations += 1
        for k in range(1,X+1):
            if gcd(k,W)>1:
                continue
            err = W*(k+1)/(X*(L-W/X))
            probs = [sum(t for n,t in mu.items() if n%k==a) for a in range(k)]
            for prob in probs:
                assert abs(float(prob*Z)-phi*L/(W*k))<=phi/X+1e-13
                assert abs(float(k*prob-1))<=err+1e-13
                residues += 1
            assert float(sum(abs(prob-F(1,k)) for prob in probs))<=err+1e-13
            eta = {n:k*t for n,t in mu.items() if n%k==0}
            t = distance({k*n:m for n,m in mu.items()},eta)
            sides = sum(F(1,n) for n in range(1,X*X) if gcd(n,W)==1
                        and (X<=n*k and n<X or X**2<=n*k and n<X**2))
            assert t*Z==sides
            assert float(t)<=(2*log(k)+W*k/X*(1+1/X))/(L-W/X)+1e-13
            scales += 1
    print("第 3 节复算",profiles,"个调和分布、",translations,"个平移、",
          residues,"个剩余类及",scales,"个伸缩。")


def local_kernels():
    # 逐一计数两变量三行的局部核，允许行在特殊素数处失去独立性。
    tests = 0
    for p in [2,3,5,7]:
        for coeff in [1,2,3,5,7,11]:
            for a in product(range(3),repeat=3):
                A,B,_ = sorted(a,reverse=True)
                q = p**A
                points = sum(x%p**a[0]==y%p**a[1]==(x+coeff*y)%p**a[2]==0
                             for x,y in product(range(q),repeat=2))
                alpha = F(points*p**sum(a),q*q)
                beta = 0 if not B else p**(sum(a)-A-(B if coeff%p else 0))-1
                assert 0<=alpha-1<=beta
                assert 1+beta<=p**sum(a)
                if not B:
                    assert alpha==1
                tests += 1
    print("第 3 节复算",tests,"组三行线性系统的局部核及超出量的界。")


def directions():
    # 只核对有限代数恒等式，不将小例子视为符合增长假设的抽样。
    from itertools import permutations
    count = cubes = 0
    for masks in permutations(((0,),(1,),(0,1))):
        rows = [(1,0),(0,1),(1,1)]
        selected = rows[-1]
        for U,(p,q) in zip(masks,[(5,7),(11,13),(17,19)]):
            if len(U)==2:
                a,b = (q,p),(p,q)
                for x,y in product(range(1,5),repeat=2):
                    assert x*y*p*q==(x*q)*(p*y)==(x*p)*(q*y)
            else:
                a,b = [(1,k) if U==(0,) else (k,1) for k in (p,q)]
            def scale(r,v):
                return r[0]*v[0],r[1]*v[1]
            selected = scale(selected,a)
            rows = [scale(r,v) if all(r) else r for r in rows for v in
                    ((a,b) if all(r) else (a,))]
            assert len(rows)==len(set(rows)) and selected in rows
            assert all(A*D!=C*B for (A,B),(C,D) in combinations(rows,2))
        assert len(rows)==10 and gcd(*selected)==1
        others = [r for r in rows if r!=selected]
        K = [(y,-x) for x,y in others]
        def dot(a,b):
            return sum(x*y for x,y in zip(a,b))
        d = [dot(selected,h) for h in K]
        D = prod(d)
        assert D!=0
        rough = abs(D)
        while (g:=gcd(rough,6))>1:
            rough //= g
        M = 6**4*(abs(D)//rough)
        Mp = M*rough
        def v(k,t):
            return (F(t*k[0],6),t*k[1])
        base = v((selected[1],-selected[0]),M)
        assert dot(base,(6*selected[0],selected[1]))==0
        for i,h in enumerate(K):
            t = v(h,F(Mp,d[i]))
            assert all(x%6==0 for x in list(t)+list(base))
            assert dot(t,(6*selected[0],selected[1]))==Mp
            for j,(x,y) in enumerate(others):
                assert (dot(t,(6*x,y))==0)==(i==j)
                assert dot(base,(6*x,y))!=0
                count += 1
        d = len(others)
        choices = [(u+3,4*u+1) for u in range(d)]
        root = 101+Mp*sum(a for a,b in choices)
        retained = set()
        for w in product(range(2),repeat=d):
            assert 101+Mp*sum(t[j] for t,j in zip(choices,w))==root+Mp*sum(
                b-a for (a,b),j in zip(choices,w) if j)
            retained.update((i,w[:i]+w[i+1:]) for i in range(d))
            cubes += 1
        assert len(retained)==d*2**(d-1)
    print("第 4 节复算 6 种掩码次序下",count,"对行与方向的响应、",
          cubes,"个顶点及保留权重数。")


def cyclic_cubes():
    # 以小整数核对投影能量差，以及周期延拓、边界对称差和立方体平均。
    def norm(u):
        return sum(t*t for t in u)
    for x in product(range(3),repeat=4):
        y = [F(x[i]+x[i^1],2) for i in range(4)]
        z = [F(sum(x),4)]*4
        assert norm(a-b for a,b in zip(y,z))==norm(y)-norm(z)
    count = 0
    for q,K,t in product((2,3,4),(1,2),(2,3)):
        L = K*q
        vertices = list(subsets(range(1,t+1),0))
        def cube(h):
            return [h[0]+sum(h[j] for j in J) for J in vertices]
        domain = {(x,*v) for x in range(L)
                  for v in product(range(1-L,L),repeat=t)
                  if all(0<=y<L for y in cube((x,*v)))}
        assert len(domain)>=comb(L+t,t+1)
        full = list(product(range(q),repeat=t+1))
        def plus(a,b):
            return tuple(x+y for x,y in zip(a,b))
        err = 0
        for r in full:
            diff = len(domain^{plus(h,r) for h in domain})
            assert diff<=2*L**t*sum(cube(r))
            err += diff
        def parities(h):
            return tuple(y%q for y in cube(h))
        mass = Counter(map(parities,domain))
        periodic = Counter(map(parities,full))
        for f in product([-1,1],repeat=q):
            def numerator(data):
                return sum(n*prod(f[i] for i in w) for w,n in data.items())
            assert abs(numerator(mass)*len(full)-numerator(periodic)*len(domain))<=err
            count += 1
    print("第 5 节复算 81 组嵌套投影，核对",count,"组区间与循环群立方体的边界估计。")


def progressions():
    # 在分母固定的短等差数列上按原文节点取整并作拉格朗日插值。
    n = m = 0
    for q in range(1,6):
        H = 2*q+2
        nodes = [round(F(j*(H-1),q)) for j in range(q+1)]
        assert all(2*q*(b-a)>=H-1 for a,b in zip(nodes,nodes[1:]))
        for e in range(1,q+1):
            for gap in [30,60,90]:
                S = 30*H*gap
                Z = 50*S**(q+3)
                def step(z):
                    return S+1+gap*z
                def value(z):
                    return sum((-1)**i*comb(z,i) for i in range(q-e+1))
                def theta(z):
                    return value(z)+F(1,2**e*Z**e)
                tab = {z:round(step(z)**e*theta(z)) for z in nodes}
                for z in range(H):
                    t = step(z)
                    assert S<=t<2*S and gcd(t,30)==1
                    R = sum(tab[x]*prod(F(z-y,x-y) for y in nodes if x!=y)
                            for x in nodes)
                    assert R==t**e*value(z)
                    assert abs(R-t**e*theta(z))<=F(S,Z)**e
                    assert (R/t**e).denominator==1 and abs(theta(z)-R/t**e)<=F(1,Z**e)
                    n += 1
    # 细剩余类的拆分涵盖不互素的情形。
    for q,t in product(range(1,9),repeat=2):
        for a,b0,y in product(range(q),range(t),range(-9,10)):
            b = a+q*b0
            assert ((a+q*y-b)%(q*t)==0)==((y-(b-a)//q)%t==0)
            m += 1
    print("第 6 节复算",n,"个插值点及",m,"组剩余类等价关系。")


def faces():
    # 三维立方体，取二步的整数上三角群作非交换的有限次代数检验。
    unit = 0,0,0
    def mul(g,h):
        a,b,c = g
        x,y,z = h
        return a+x,b+y,c+z+a*y
    def inv(g):
        a,b,c = g
        return -a,-b,a*b-c
    def total(rows):
        a = unit
        for b in rows:
            a = mul(a,b)
        return a
    order = sorted(range(8),key=int.bit_count)
    def cube(coef):
        return [total(coef[d] for d in order if d&x==d) for x in range(8)]
    def recover(vertices):
        coef = {}
        for x in order[:-1]:
            known = total(coef[d] for d in coef if d&x==d)
            coef[x] = mul(inv(known),vertices[x])
        coef[7] = unit
        return coef
    count = 0
    for a,b,c in product(range(-2,3),repeat=3):
        def make(d):
            if d==7:
                return unit
            if d.bit_count()==2:
                return 0,0,a*b+d*c
            return a+d,b-d*c,c*d
        coef = list(map(make,range(8)))
        values = cube(coef)
        assert list(map(recover(values).get,range(8)))==coef
        for r in range(8):
            reflected = [values[i^r] for i in range(8)]
            got = recover(reflected[:7])
            assert cube(got)==reflected and all(got[j][:2]==(0,0) for j in [3,5,6])
            count += 1
    # 核对有限商上所取二项式周期，亦含负整数自变量。
    def binom(b,j):
        return prod(range(b-j+1,b+1))//factorial(j)
    periods = 0
    for a,s,b in product(range(1,11),range(1,6),range(-15,16)):
        for j in range(s+1):
            assert (binom(b+a*factorial(s),j)-binom(b,j))%a==0
            periods += 1
    print("第 7 节复算",count,"次逐面重构与反射及",periods,"个二项式周期实例。")


def alignment():
    # 式 (8.1)、(8.2)、(8.6)。目标尾部与当前块的尾部可以不同。
    shifts = cases = 0
    for i in range(4,8):
        power = lambda I: sum(2**(i-j) for j in I)
        for T0 in subsets(range(1,i)):
            k = 2
            scale = lambda I: prod(F(j+1,j+2) for j in I)
            new = lambda I: scale(I)*F(k)**(power(set(I)-{i})-(power(T0) if i in I else 0))
            assert new(T0+(i,))==scale(T0+(i,))
            for j in range(3,i):
                for P in subsets(range(1,j-1)):
                    for C in subsets(range(max(P)+1,j)):
                        A,U = P+(j,), C+(i,)
                        exponent = power(A)-power(C)+power(T0)
                        assert exponent>0
                        assert new(A)/new(U)==scale(A)/scale(U)*k**exponent
                        cases += 1
    # 式 (8.9)–(8.11)、(8.16)、(8.21)。用正负位移，包含尾部积不整除 q 的实例。
    nondiv = 0
    for w,W in [(2,2),(3,6),(5,30)]:
        M = W**(w+1)
        L = M*W**w
        for t in range(1,23):
            if gcd(t,W)!=1:
                continue
            for a in (1,7,11):
                q = W**(w+1)*a//W
                r = (q*pow(t,-1,L))%L
                delta = (q-t*r)//M
                assert q%W==r%W==delta%(W**w)==0
                assert q==t*r+M*delta
                nondiv += q%t!=0
                for p,v,m in product((17,31,101),(-1,0,3),range(-4,5)):
                    y = t*(p+v*r)
                    z = t*(p+(v+m)*r)
                    assert z+M*m*delta==y+m*q
                    base,rv = t*p%M,y%M
                    Y = 37
                    X = (t*p-base)//M-Y
                    value = X+Y+F(base+t*v*r-rv,M)+F(m*(q-t*r),M)
                    assert value==(y-rv)//M+m*delta and value.denominator==1
                    shifts += 1
    assert nondiv
    # 式 (8.22)、(8.24) 的弱、严不等号和误差余量。以 tau/8 作单位。
    for c,r in product(range(25),repeat=2):
        closed = c<=12 or r>=12
        opened = c<14 or r>10
        assert not closed or opened
        for dc,dr in product(range(-1,2),repeat=2):
            assert not opened or c+dc<=16 or r+dr>8
    print("第 8 节复算",cases,"个尺度更新，",shifts,"组位移与数组指数，以及 625 组阈值。")


if __name__ == "__main__":
    separation()
    product_chain()
    forms()
    harmonic()
    local_kernels()
    directions()
    cyclic_cubes()
    progressions()
    faces()
    alignment()

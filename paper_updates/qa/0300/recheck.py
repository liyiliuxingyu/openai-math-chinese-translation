"""第 300 篇的有限复算。只检验所列实例及恒等式，不验证全部证明。"""
from fractions import Fraction as F
from itertools import product


def dyadic():
    """对短区间上的全部子集直接核对二进区间估计。"""
    cases = 0
    for k,m in product(range(3,6),range(4)):
        length = 2**m
        def free(s):
            return not any(all(a+i*d in s for i in range(k))
                           for a in s for d in range(1,length//(k-1)+1))
        sets = [{j for j in range(1,length+1) if mask >> (j-1) & 1}
                for mask in range(1 << length)]
        rk = max(len(s) for s in sets if free(s))
        for s in sets:
            shifted = {j+length-1 for j in s}
            assert free(shifted) == free(s)
            if free(shifted):
                assert sum(F(1,a) for a in shifted) <= F(len(s),length) <= F(rk,length)
                cases += 1
    print("二进区间的平移、计数和倒数和估计通过，检查",cases,"个不含相应等差数列的子集。")


def patches():
    """第 2 节。图 1 的坐标变换、唯一整数对与三角递推的若干实例。"""
    def S(x,y):
        return x-1,y-(1+x)/2
    q = F(1,4)
    vertices = {(x,y) for x,y in product((F(3,4),F(5,4)),
                (F(5,8),F(7,8),F(9,8),F(11,8))) if all(abs(i)==q for i in S(x,y))}
    assert vertices == {(F(3,4),F(5,8)),(F(5,4),F(7,8)),
                        (F(5,4),F(11,8)),(F(3,4),F(9,8))}
    pairs = [(x,y) for x,y in product(map(F,range(-2,4)),repeat=2)
             if max(map(abs,S(x,y))) <= q]
    assert pairs == [(1,1)]
    # 非降多项式 R_i = 2 + p + d_* + ∑_{j>i} Q_j²。
    checks = 0
    for D,p,T in product(range(1,6),range(2,7),range(1,10)):
        def loss(x,i):
            return 2+p+(2+p)**2+sum(q*q for q in x[i+1:])
        widths = [5+i for i in range(D)]
        major = widths[:]
        for i in reversed(range(D)):
            major[i] += T*loss(major,i)
        for _ in range(T):
            widths = [v+loss(widths,i) for i,v in enumerate(widths)]
            assert all(x<=y for x,y in zip(widths,major))
            checks += 1
    # 原检验 B=1 的得分及两次目标折减。
    for t in range(1,101):
        a,g = F(t,100),F(1,t)
        c = g/10
        assert a-(1-c)*a == c*a
        assert (1-c)*(1+g)*(1-c) > 1+g/2
    print("图 1 四个顶点与唯一整点、", checks, "步宽度递推、100 组目标折减通过。")


def coordinates():
    """第 3 节。二维本原直线、整系数提升和小盒的立方体归一化。"""
    from math import gcd
    cases = lifts = 0
    for a,b in product(range(-5,6),repeat=2):
        if gcd(a,b) != 1:
            continue
        # W 由 (a,b) 张成。(-b,a) 点乘所得的投影坐标是层片指标。
        r,s = next((u,v) for u,v in product(range(-5,6),repeat=2) if a*v-b*u==1)
        for x,y in product(range(-3,4),repeat=2):
            z,w = b*x-a*y, s*x-r*y
            assert (x+z*r,y+z*s)==(w*a,w*b)
            assert (x,y)==(w*a-z*r,w*b-z*s)
            for m in (2,3,5):
                assert ((b*(x%m)-a*(y%m))%m,(s*(x%m)-r*(y%m))%m)==(z%m,w%m)
                assert ((w*a-z*r)%m,(w*b-z*s)%m)==(x%m,y%m)
            cases += 1
    # 二次例子。C(s)=(1+δ)s² + 1/3，ψ(t)=2t−3，中心 1/3。
    # 对三种宽度和不同代表元核对原始槽位与提升的负号。
    for d in (1024,2048,4096):
        for t,h in product(range(6),range(-3,4)):
            u = 2*t-3
            c = F(1,3)+h
            C = (1+F(1,d))*u*u+F(1,3)
            y,beta,l,b0 = F(u*u,d),u*u-h,-F(1,3),h
            assert C-c == y+beta and abs(y)<F(1,16)
            assert beta+b0 == u*u and beta+b0-C-l == b0-c-l-y
            assert 4-4*(1+F(1,d)) == -F(4,d)
            lifts += 1
    # 一维区间。逐一核对所有顶点及起点数，常函数的归一化幂应为一。
    counts = []
    for n,q in product(range(1,6),range(1,4)):
        count = 0
        const = 1
        for h in product(range(1-n,n),repeat=q):
            sites = [sum(a*b for a,b in zip(h,w)) for w in product((0,1),repeat=q)]
            valid = [x for x in range(n) if all(0<=x+v<n for v in sites)]
            assert len(valid)==max(0,n-sum(map(abs,h)))
            count += len(valid)
        # 与分层求差分时的维数递推比较，包含退化立方体。
        def power(size,degree):
            if degree==0:
                return size*const
            return sum(power(size-abs(h),degree-1) for h in range(1-size,size))
        assert count>=n and F(power(n,q),count)==1
        counts.append(count)
    print("幺模坐标与剩余类",cases,"组，整系数提升",lifts,"组，15 个小盒实例中立方体合计",sum(counts),"个。")


def cut():
    """第 4 节。核投影和整数组转移。仅核对具体数据上的代数等式。"""
    import math
    trials = 0
    for u,h,t in product(range(-3,4),range(1,8),range(-4,5)):
        # λ=(1,h)，e=(1−ht,t)，λe=1。
        old = (F(3*u*u-4,7),F(u+5,11))
        sec = (1-h*t,t)
        lam = lambda x:x[0]+h*x[1]
        new = [x-lam(old)*a for x,a in zip(old,sec)]
        assert lam(sec)==1 and lam(new)==0
        for a,b in product(range(-1,2),repeat=2):
            const = (F(1,19),F(-1,17))
            error = (F(u,65536),F(-u,131072))
            incoming_b = (a,b)
            for i in (0,1):
                integer = (u*u-2,u+1)[i]
                incoming = old[i]-new[i]-const[i]-integer-error[i]
                old_b = (u+h,a-t)[i]
                new_b = old_b-incoming_b[i]-integer
                assert new_b+incoming_b[i]+integer==old_b
                assert old_b-old[i] == (new_b-new[i])+(incoming_b[i]-incoming)-const[i]-error[i]
            trials += 1
    # 独立枚举小模数上的一元二次式，检查引理 4.5 证明中 Vandermonde 步骤。
    checked = 0
    for p,e in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1)):
        size = p**e
        for a,b,c in product(range(size),repeat=3):
            if math.gcd(a,b,c,p)!=1:
                continue
            roots = [x for x in range(size) if (a*x*x+b*x+c)%size==0]
            ell = (e+5)//6
            assert len({x%(p**ell) for x in roots})<=2
            assert len(roots)*p**ell <= 2*size
            checked += 1
    print("第 4 节核投影与余量转移",trials,"组，一元多项式的零点剩余类计数",checked,"组。")


def relative():
    """第 5 节。选择向量、混合立方体与加权测度变换。"""
    from itertools import combinations
    from collections import Counter
    from math import factorial
    # 将（各变量之和）的 j 次幂作为 j 个因子的乘积展开，独立于阶乘公式计数。
    coefficients = pairs = 0
    for j in range(1,6):
        for q in range(1,j+1):
            alpha = tuple(i%2 for i in range(q))
            for beta in product(range(2),repeat=q):
                active = [i for i in range(q) if alpha[i]==beta[i]]
                want = [j-q+1]+[1]*(q-1)
                found = sum([seq.count(i) for i in range(q)]==want
                            for seq in product(active,repeat=j))
                assert found==(factorial(j)//factorial(j-q+1) if alpha==beta else 0)
                coefficients += 1
    for n,q in product(range(2,6),range(1,4)):
        sites = list(product((0,1),repeat=q))
        # 同一立方体不同顶点。固定第一个顶点后按增量枚举第二个。
        for a,b in combinations(sites,2):
            outcomes = Counter(sum((s-t)*u for s,t,u in zip(a,b,h))%n
                               for h in product(range(n),repeat=q))
            assert outcomes=={v:n**(q-1) for v in range(n)}
            pairs += 1
        clones = [tuple((1+copy if x else 0) for x in v)
                  for copy in range(4) for v in sites if any(v)]
        assert len(set(clones))==4*(2**q-1)
    # 包含零质量点的测度。以 ν 为权改换测度后检验所有指示函数。
    weights = [0,2,3,5,7]
    site = [0,4,1,2,8]
    mu = [F(v,sum(weights)) for v in weights]
    m = [F(v*len(site),sum(site)) for v in site]
    rel = [F(sum(weights),len(weights))*v/w if w else 0 for v,w in zip(m,weights)]
    assert sum(mu)==1
    for flags in product((0,1),repeat=5):
        assert sum(v*f for v,f in zip(m,flags))/5==sum(u*r*f for u,r,f in zip(mu,rel,flags))
    assert F(8,9)-F(1,8)==F(55,72) and F(55,72)**2>F(1,2)
    print("第 5 节选择向量的系数",coefficients,"组，顶点对",pairs,"组，32 个掩码的换测度及截断常数通过。")


def forward():
    """第 6 节。线性同余输出下的形式截面，以及停止后的末端质量。"""
    from math import gcd,comb,lcm
    for ell,j in product(range(1,5),range(1,5)):
        degrees = [sum(e) for e in product(range(j+1),repeat=ell)]
        assert sum(0<d<=j for d in degrees)==comb(ell+j,j)-1
        assert sum(d<j for d in degrees)==comb(ell+j-1,j-1)
    for z in range(2,41):
        M = 1
        for p in range(2,z+1):
            if all(p%k for k in range(2,p)):
                q = p
                while q*p<=z:
                    q *= p
                M *= q
        assert M==lcm(*range(1,z+1))
    # v_f=2, b(x,r)=x_1+c x_2+r。模 p 的解筛去奇异矩阵后逐层比较。
    count = 0
    for p,c in product((2,3,5),range(4)):
        first = None
        for depth in (1,2):
            q = p**depth
            solutions = [(a,b,u,v) for a,b,u,v in product(range(q),repeat=4)
                         if (a+c*u-1)%q==0 and (b+c*v+1)%q==0 and gcd(a*v-u*b,p)==1]
            if first is None:
                first = set(solutions)
            assert all(tuple(x%p for x in mat) in first for mat in solutions)
            assert F(len(solutions),q*q)==F(len(first),p*p)==F(p-1,p)
            # 直接核对增量 (s,h) 和改变基点前后的输出，不假设系数有界。
            for a,b,u,v in solutions:
                for x,y,r,s,h in [(2,0,-4,1,1),(-1,7,64,-2,3),(0,-2,0,0,-5)]:
                    out=x+a*s+b*h+c*(y+u*s+v*h)+r+h
                    assert (out-(x+c*y+r)-s)%q==0
                count += 1
    # 以零计入停止的结果，遍历四个末端值及三个阈值。
    tails = 0
    for Y in product([F(i,4) for i in range(5)],repeat=4):
        mean = sum(Y)/4
        for a in (F(1,4),F(1,2),F(3,4)):
            eta = F(1,8)
            if mean >= (1-eta)*a:
                threshold = (1-2*eta)*a
                assert F(sum(v>=threshold for v in Y),4)>=mean-threshold>=eta*a
                tails += 1
    print("第 6 节检验 16 组单项式计数、39 个最小公倍数、",count,"个截面与",tails,"组末端均值。")


def payoffs():
    """第 7 节。只核对截断函数的体积、有限标志、纤维积示例和目标值折减。"""
    from math import prod
    # 分段线性函数在各断点之间按梯形求积。
    volumes = 0
    for r,g in product((F(1,8),F(2,5),F(3,2)),(F(1,100),F(1,8),F(1,4))):
        def integral(a,b):
            return 2*(a*r + (b-a)*r/2)
        for d in range(1,9):
            lo = integral(1-g,1)**d
            hi = integral(1+g,1+2*g)**d
            assert lo==((2-g)*r)**d and hi==((2+3*g)*r)**d
            assert 1<=hi/lo<=(1+3*g)**d
            volumes += 1
    # 式 (7.8) 与 (7.9)。在 Z=13 下遍历每一种坏素数集合。
    primes = (2,3,5,7,11,13)
    flags = witnesses = 0
    Z = 13
    for logT,bits in product(range(1,7),product((0,1),repeat=6)):
        T = 2**logT
        bad = [p for p,m in zip(primes,bits) if m]
        trunc = sum((-1)**sum(mask) for mask in product((0,1),repeat=len(bad))
                    if prod(p for p,m in zip(bad,mask) if m)<=T)
        if prod(bad)<=T:
            assert trunc==int(not bad)
        else:
            assert abs(trunc-int(not bad))<=1+T
            if not any(p>T for p in bad):
                d = 1
                for p in bad:
                    d *= p
                    if d>T:
                        break
                assert T<d<=T*T and prod(bad)%d==0
                Q = 1
                for p in bad:
                    if d%p==0:
                        power = p
                        while power*p<=Z:
                            power *= p
                        Q *= power
                assert Q%d==0 and Q<=Z**(2*logT)
                witnesses += 1
        flags += 1
    # 式 (7.12) 的一个有限模型。取 Heisenberg 群与加法群的直积，投影遗忘第四坐标。
    pairs = 0
    for p in (2,3,5):
        points = list(product(range(p),repeat=4))
        def mul(a,b):
            x,y,z,t = a
            u,v,w,r = b
            return ((x+u)%p,(y+v)%p,(z+w+x*v)%p,(t+r)%p)
        def image(a):
            x,y,z,t = a
            return ((x,y,t),(x,y,z))
        assert len(set(map(image,points)))==len(points)
        assert set(map(image,points))=={(l,r) for l,r in product(product(range(p),repeat=3),repeat=2)
                                       if l[:2]==r[:2]}
        for a,b in product(points,repeat=2):
            l,r = image(a)
            u,v = image(b)
            assert image(mul(a,b))==(tuple((i+j)%p for i,j in zip(l,u)),
                                     mul((*r,0),(*v,0))[:3])
            pairs += 1
    discounts = 0
    for m,n,i,j in product(range(5),range(5),range(-1,2),range(-1,2)):
        for eta,lam in product((F(1,100),F(1,7),F(1,2)),(F(1,9),F(3,4),F(1))):
            a,b = m*(1+i*eta),n*(1+j*eta)
            assert m-lam*(1-eta)*n/(1+eta)>=(a-lam*b)/(1+eta)
            discounts += 1
    print("第 7 节核对",volumes,"组体积、",flags,"组标志、",witnesses,
          "个乘积见证、",pairs,"对群元素及",discounts,"组折减。")


def active():
    """第 8 节。在非交换群中核对左右顺序，另把期望的周期性与逐项周期性分开。"""
    def mul(a,b):
        x,y,z = a
        u,v,w = b
        return x+u,y+v,z+w+x*v
    def inv(a):
        x,y,z = a
        return -x,-y,x*y-z
    group = list(product(range(-1,2),repeat=3))
    unit = (0,0,0)
    errors = 0
    for x,y in product(group,repeat=2):
        ratio = mul(x,inv(y))
        assert mul(ratio,y)==x
        assert (ratio==unit)==(x==y)
        errors += int(mul(y,ratio)!=x)
        for s in group:
            assert mul(inv(mul(s,x)),mul(s,y))==mul(inv(x),y)
    assert errors>0
    # 对角求值在交换输入时的修正项。
    for v,z,w in product(range(-2,3),repeat=3):
        def P(x,t):
            return x,t,x*x+x*t
        a,b = P(v+z,w),P(v+w,w)
        u = mul(a,inv(b))
        assert mul(u,b)==a and (w!=z or u==unit)
    # 模 2 的两个代表 t,t+2。均匀常数平移后取期望。
    tests = 0
    for q in (3,5,7):
        for t in range(6):
            for f in [lambda u:int(u==0), lambda u:F(u,q)]:
                avg = [sum(F(f((s+i)%q)) for i in range(q))/q for s in (t,t+2)]
                assert avg[0]==avg[1]
                tests += 1
        assert F(0,q)!=F(2%q,q)
    print("第 8 节核对 729 个比值、19683 组公共左因子消去、125 组带标记修正与",tests,
          "组平均。把比值改为从右侧乘入有",errors,"个反例。")


def extraction():
    """第 9 节。选取一个仿射测试例，在非域上逐点核对截面公式。"""
    from collections import Counter
    from math import gcd
    discounts = 0
    for eta,lam in product((F(1,100),F(1,4)),(F(1,7),F(1,2),F(1))):
        for p,n,ok in product(range(4),range(4),range(2)):
            for weight in (ok*(1-eta),F(1),1+eta):
                assert weight*(p-lam*(1-eta)*n/(1+eta)) >= (1-eta)*(ok*p-lam*n)
                discounts += 1
    # 额外列的系数恰为一。独立枚举可能的整数列值，不作模约化。
    inactive = 0
    for x,a,b,s in product(range(-8,9),range(-2,3),range(-2,3),range(1,5)):
        actual = [t for t in range(-3,4) if t%s==0 and 1+a*b+t==x]
        t = x-1-a*b
        assert actual==([t] if abs(t)<=3 and t%s==0 else [])
        inactive += 1
    # v_f=2, m_b=1, l=J=2, b(x,r)=x_1+c x_2+r。选择行列式为单位的矩阵。
    # 比较两侧测度在每个单点的值，原点只枚举一次。
    cases = 0
    for m,c in product((4,6,8,9,10,12),(-2,0,3)):
        matrices = [(a,b,u,v) for a,b,u,v in product(range(m),repeat=4)
                    if (a+c*u-1)%m==0 and (b+c*v+1)%m==0 and gcd(a*v-u*b,m)==1]
        weight = F(len(matrices),m**2)
        origins = [(x,y,V) for x,y in product(range(m),repeat=2) if (x+c*y)%m==0
                   for V in matrices]
        assert F(len(origins),m**3)==weight<=1
        for B,r in product(range(m),repeat=2):
            counts = Counter()
            for x,y,(a,b,u,v) in origins:
                z,w = x+a*B+b*r,y+u*B+v*r
                assert (z+c*w+r-B)%m==0
                assert (z-a*B-b*r,w-u*B-v*r)==(x,y)
                counts[z%m,w%m] += 1
            for x,y in product(range(m),repeat=2):
                left = F(m,m**2)*int((x+c*y+r-B)%m==0)*weight
                right = F(counts[x,y],m**3)
                assert left==right
                cases += 1
    print("第 9 节核对",discounts,"组去标志折减、",inactive,
          "组非活跃整数代换及",cases,"个截面测度等式。")


def closing():
    """第 10 节的三角上界，第 11 节的分部求和及尾积分。"""
    # 三个权，从最高权向下取每次都达到上界的情形。
    steps = 0
    for initial in product(range(3),repeat=3):
        for T,d0 in product(range(1,9),range(1,5)):
            def increments(d):
                a,b,c = d
                return (d0+(b+c*c)**2,d0+c*c,d0)
            env = list(initial)
            for i in (2,1,0):
                env[i] += T*increments(env)[i]
            d = list(initial)
            for _ in range(T):
                d = [x+y for x,y in zip(d,increments(d))]
                assert all(x<=y for x,y in zip(d,env))
                steps += 1
    horizons = 0
    for b,a,q in product(range(1,17),range(1,17),range(1,6)):
        if a>b:
            continue
        target,gain = F(a,2*b),1+F(1,q)
        n = 0
        while target*gain**n<1:
            n += 1
        T = n+1
        assert target*gain**(T-2)<1<=target*gain**(T-1)<target*gain**T
        horizons += 1
    print("第 10 节检查",steps,"步三层维数递推及",horizons,"组密度与增益。")
    sums = 0
    for vals in product((0,1),repeat=8):
        A = [sum(vals[:u]) for u in range(9)]
        for x in range(1,9):
            tail = sum(F(vals[n-1],n) for n in range(x+1,9))
            partial = F(A[8],8)-F(A[x],x)+sum(F(A[m],m*(m+1)) for m in range(x,8))
            assert tail==partial
            sums += 1
    # b 为正整数时反复分部积分，约去 exp(-v0) 后比较多项式。
    gamma = 0
    for b in range(1,11):
        for v0 in range(2*b,2*b+21):
            value = 1
            for i in range(1,b+1):
                value = v0**i+i*value
            assert v0**b<=value<=2*v0**b
            gamma += 1
    print("第 11 节检查",sums,"组有限分部求和及",gamma,"组整数指数尾积分。")


def symbols():
    """附录 A 和 B。高斯整数的小例子全部在双精度的精确整数范围内。"""
    def cubes(f,j,m=0):
        n,z = 0,0
        # 只须从有支撑的根点及 j 个相邻顶点出发。
        for x,*v in product(f,repeat=j+1):
            a = 1
            for w in product((0,1),repeat=j):
                y = x+sum(i*(b-x) for i,b in zip(w,v))
                if m:
                    y %= m
                if y not in f:
                    break
                a *= f[y].conjugate() if sum(w)%2 else f[y]
            else:
                n += 1
                z += a
        return n,z
    for T in range(1,6):
        f = {i:complex(2-i,2*i-3) for i in range(T)}
        for j in range(1,4):
            n,z = cubes(f,j)
            assert (n,z)==cubes(f,j,4*T) and z.imag==0 and z.real>=0
            if j==1:
                assert n==T*T and z==sum(f.values())*sum(f.values()).conjugate()
            else:
                N,Z = 0,0
                for h in range(1-T,T):
                    d = {i:f[i]*f[i+h].conjugate() for i in f if i+h in f}
                    a,b = cubes(d,j-1)
                    N,Z = N+a,Z+b
                assert n==N and z==Z
    faces = 0
    for side in [(1,3),(2,3),(2,1,4),(2,3,2)]:
        def phi(x):
            a,v = 1,1
            for t,i in zip(side,x):
                v += a*i
                a *= 4*t
            assert 1<=v<=a
            return v
        Q = list(product(*(range(t) for t in side)))
        for u,v,w,z in product(Q,repeat=4):
            assert (phi(u)+phi(v)==phi(w)+phi(z))==all(
                a+b==c+d for a,b,c,d in zip(u,v,w,z))
            faces += 1
    print("附录 A 检查 15 组立方体和、10 组加权差分及",faces,"组二维面。")
    # (u,du) 表示 u+εdu，ε²=0。用整数 Heisenberg 群直接相乘。
    def mul(a,b):
        return a[0]*b[0],a[1]*b[0]+a[0]*b[1]
    def plus(*xs):
        return tuple(map(sum,zip(*xs)))
    def sub(a,b):
        return tuple(x-y for x,y in zip(a,b))
    def mult(a,b):
        x,y,z = a
        r,s,t = b
        return plus(x,r),plus(y,s),plus(z,t,mul(x,s))
    def val(a):
        return tuple(x[0] for x in a)
    def diff(a):
        return tuple(x[1] for x in a)
    def adj(a,v):
        x,y,_ = val(a)
        r,s,t = v
        return r,s,t+x*s-y*r
    def inv0(a):
        x,y,z = val(a)
        return ((-x,0),(-y,0),(x*y-z,0))
    def Y(a):
        return diff(mult(a,inv0(a)))
    def insert(v):
        return tuple((0,-x) for x in v)
    def arc(t,c):
        return ((t*c,c),(t+c,1),(c*t*t,2*c*t))
    cases = 0
    for t,i,j,k in product(range(-2,3),repeat=4):
        a,p,b = arc(t,i),arc(t,j),arc(t,k)
        q = mult(mult(a,p),b)
        e,m = (i,k,0),(j,t,0)
        relative = mult(mult(insert(e),q),mult(insert(m),inv0(q)))
        assert val(relative)==(0,0,0)
        assert diff(relative)==sub(sub(Y(q),e),adj(q,m))
        assert Y(q)==plus(Y(a),adj(a,Y(p)),adj(mult(a,p),Y(b)))
        r = (j,-k,t)
        s = sub(Y(q),adj(q,r))
        sp = adj(inv0(a),sub(s,Y(a)))
        rp = sub(adj(b,r),Y(b))
        assert Y(p)==plus(sp,adj(p,rp))
        cases += 1
    print("附录 B 复算",cases,"组对偶数上的相对乘积、乘积法则和因子变换。")


def shift():
    """附录 C。在 Z/5Z 中检验局部矩比较，再在有理 Heisenberg 群检验投影。"""
    checked = positive = 0
    family = [(a,b,c,0,0) for a,b,c in product((-1,0,1),repeat=3)]
    for S in [(0,),(-1,0,1),(0,1,3,4)]:
        # 乘去等式两侧相同的求和分母。差中第二个变量始终带负号。
        def moment(a,b,j,sgn):
            return sum(sum(a[i]*b[(s+sgn*t-sgn*i)%5] for i in range(5))**j
                       for s,t in product(S,repeat=2))
        cross = {(a,j):moment(a,a,j,-1) for a in family for j in range(1,7)}
        assert min(cross.values())>=0
        positive += len(cross)
        for a,b,j in product(family,family,(2,4,6)):
            assert moment(a,b,j,1)**2<=cross[a,j]*cross[b,j]
            checked += 1
    def mul(a,b):
        x,y,z = a
        u,v,w = b
        return x+u,y+v,z+w+x*v
    def inv(a):
        x,y,z = a
        return -x,-y,x*y-z
    def same(a,b):
        return all(t.denominator==1 for t in mul(inv(a),b))
    cases = bad = 0
    for i,j,k,m,n in product(range(-2,3),repeat=5):
        E,b,z = (F(i,5),F(m,3),1),(F(j,3),F(k,2),0),(F(i,2),F(j,3),F(1,5))
        lattice,kap = (k,m,n),(m,n,j)
        R = mul(lattice,z)
        Z = mul(mul(E,b),mul(R,kap))
        base = mul(inv(E),Z)
        actual = mul(mul(base,inv(kap)),inv(z))
        assert actual==mul(b,lattice) and same(actual,b)
        bad += not same(mul(mul(base,inv(z)),inv(kap)),b)
        cases += 1
    assert bad
    print("附录 C 检查",positive,"个非负矩、",checked,"组局部矩比较及",cases,
          "组投影。互换末两逆元使其中",bad,"组投影不再相等。")


def counting():
    """附录 D。核的混合系数、轴压缩、整系数代换和取整槽位。"""
    # 把 ±sqrt(b(1-b)) 视为同一个随机变量，直接对两种取值作平均。
    kernels = 0
    for i,u,v in product(range(13),range(8),range(8)):
        b = F(i,12)
        a,c = 1+b*(u-1),1+b*(v-1)
        d = b*(1-b)*(u-1)*(v-1)
        assert a*c+d==1-b+b*u*v
        assert a*c-d==1+b*(u+v-2)+(2*b*b-b)*(u-1)*(v-1)
        if b==F(1,4):
            assert a*c-d==F(3+3*u+3*v-u*v,8)
        if b==1:
            assert a*c-d==u*v
        kernels += 1
    # M_r 中两类乘法损失的指数。一轮压缩所乘的新因子只进入第二个指数。
    grid = 0
    for sides in product(range(1,6),repeat=4):
        A,xi,eps = 1,1,0
        coeff = 0
        for r,x in enumerate(sides,1):
            coeff += F(1,A)
            A *= x
            xi *= x
            eps = x*(eps+1)
            assert xi==A and F(eps,A)==coeff<=r
            grid += 1
    # 原始多项式片有两个槽位，权分别为一和二。
    changes = 0
    for u,b,c in product(range(-5,6),repeat=3):
        x = b+4*u
        y = c+20*u*b+45*u*u+2*b*b
        A = F(13,3)*u
        def B(z):
            return F(7,3)*u*z+F(11,5)*z*z
        assert (x-A,y-B(x))==(b-F(u,3),c-F(3*b*b-u*b-7*u*u,15))
        changes += 1
    crt = 0
    for p,q in [(3,5),(5,7),(7,11)]:
        N = p*q
        values = set()
        for u,v in product(range(p),range(q)):
            t = u*q*pow(q,-1,p)+v*p*pow(p,-1,q)-N*(3*u+1)
            slot,n = divmod(t,N)
            assert (n%p,n%q)==(u,v)
            values.add(n)
            for center in (F(1,4),F(1,2),F(3,4)):
                r = slot-F(t,N)+center
                assert center-r==F(n,N)
                if abs(r)<F(1,4):
                    assert 0<n<N and abs(1+r)>F(1,4) and abs(r-1)>F(1,4)
                    crt += 1
        assert values==set(range(N))
    print("附录 D 检查",kernels,"组配对核、",grid,"步压缩、",changes,
          "次槽位代换和",crt,"组局部化的取整余量。")


def scalar():
    """附录 E。单素数收缩、截断投影和分支深度递推的低维算例。"""
    tests = 0
    for l,q in [(2,2),(2,4),(2,8),(3,3),(3,9),(5,5)]:
        for k in range(1,4):
            f = [q*i**k-sum(t**k for t in range(q)) for i in range(q)]
            assert sum(f)==0
            norm = sum(x**2 for x in f)
            out = sum(sum(f[(x+a*u+b*v)%q] for u,v in product(range(q),repeat=2))**2
                      for x,a,b in product(range(q),repeat=3))
            # 除以 q^3 和 q^4 得输出的平方范数，输入的平方范数为 norm/q。
            assert out*l*l<=norm*q**6
            if l==q:
                assert out*l*l==norm*q**6
            tests += 1
    # 五个二元坐标的坐标和为偶数的均匀分布，只在最高层有别于均匀乘积测度。
    X = list(product(range(2),repeat=5))
    idx = range(32)
    nu = [2*(sum(x)%2==0) for x in X]
    def chi(s,x):
        return (-1)**sum(z for j,z in enumerate(x) if s&(1<<j))
    basis = [[chi(s,x) for x in X] for s in idx]
    def mean(x,y):
        return F(sum(a*b for a,b in zip(x,y)),32)
    assert all(mean(nu,basis[s])==int(s in (0,31)) for s in idx)
    assert 0 in nu and max(nu)==2
    for j in range(17):
        f = [(j*i+3*i*i+1)%13 for i in idx]
        h = [v*w for v,w in zip(f,nu)]
        co = [mean(h,b) for b in basis]
        assert sum(v*v for v in co)==mean(h,h)
        cut = [s for s in idx if s.bit_count()<=2]
        P = [sum(co[s]*basis[s][i] for s in cut) for i in idx]
        A = sum(co[s]**2 for s in cut)
        assert A==mean(P,P)==mean(h,P)==mean(nu,[v*v for v in P])
        assert A<=2*max(f)*mean(nu,f)
    depth = 0
    for d in range(17):
        N = 0
        for j in range(1,9):
            N = d+(d+1)*N
            assert N==(d+1)**j-1
            depth += 1
    print("附录 E 复算",tests,"组单素数收缩、17 组二次截断投影与",depth,"步事件数递推。")


def sampling():
    """附录 F。抽象密度与实际归一化、布尔余式和混合差分的有限算例。"""
    from itertools import combinations_with_replacement
    from math import factorial,prod,comb
    totals = 0
    by_order = 0
    for q,h in product(range(1,5),repeat=2):
        # 齐次坐标为 a0, a1, ..., aq, z。用 a_i^2=a0*a_i 和 z=0 取余。
        points = [(1,)+w+(0,) for w in product(range(2),repeat=q)]
        normal = {}
        for mon in combinations_with_replacement(range(q+2),h):
            values = tuple(prod(x[i] for i in mon) for x in points)
            if q+1 in mon:
                assert not any(values)
            else:
                S = tuple(sorted(set(mon)-{0}))
                reduced = (0,)*(h-len(S))+S
                assert values==tuple(prod(x[i] for i in reduced) for x in points)
                normal[S] = values
            totals += 1
        # 按子集包含关系取出一个单位下三角子矩阵。
        sets = sorted(normal,key=lambda x:(len(x),x))
        for j,S in enumerate(sets):
            row = points.index((1,)+tuple(int(i in S) for i in range(1,q+1))+(0,))
            assert normal[S][row]==1 and all(not normal[T][row] for T in sets[j+1:])
        assert len(sets)==sum(comb(q,i) for i in range(min(q,h)+1))
        by_order += 1
    # h 次多项式的 h 重差分只留下首项，差分间距允许为负或零。
    checks = 0
    for h in range(1,5):
        for v in range(-2,3):
            for steps in product(range(-2,3),repeat=h):
                def value(e):
                    y = v+sum(a*b for a,b in zip(e,steps))
                    return 3*y**h+sum((j+1)*y**j for j in range(h))
                out = sum((-1)**(h-sum(e))*value(e) for e in product(range(2),repeat=h))
                assert out==factorial(h)*3*prod(steps)
                checks += 1
    # 有限模型的均匀参照分布与非均匀推前分布不同。用正密度作倾斜变换。
    norm = 0
    for N in range(2,18):
        D = [F(2*i,N+1) for i in range(1,N+1)]
        rho = [w/N for w in D]
        assert sum(D)==N and sum(rho)==1
        Z = sum(a*b for a,b in zip(D,rho))
        assert Z>1 and sum(a*b/Z for a,b in zip(D,rho))==1
        norm += 1
    print("附录 F 核对",totals,"个单项式、",by_order,"组余式基、",checks,
          "组混合差分和",norm,"个倾斜分布的归一化常数。")


def cubical():
    """附录 G。核格的归一化、布尔射流像及检测转逼近的常数。"""
    from math import gcd
    cells = 0
    for a,b in product(range(-4,5),repeat=2):
        g = gcd(a,b)
        if not g:
            continue
        # 秩一映射 (a,b) 的核的一个本原生成元。
        x,y = b//g,-a//g
        assert a*x+b*y==0 and gcd(x,y)==1
        assert (x*x+y*y)*g*g==a*a+b*b
        for s,t,p in product((2,3,7),(1,4),(2,5,8)):
            cov2 = F(x*x,s*s)+F(y*y,t*t)
            j2 = F((a*s)**2+(b*t)**2,p*p)
            assert cov2==F(p*p,(g*s*t)**2)*j2
            cells += 1
    # 在两个端点 u 与 u+a 上求值，取射流 (P(u),P(u+a)-P(u))。
    # 检查像格的隶属掩码和指数。给定系数长度后逐项加上单项式的像。
    images = weights = 0
    for a,h,u in product((2,3,4),(1,2),range(-3,4)):
        M = a**h
        counts = {(0,0):1}
        for k in range(h+1):
            delta = (u+a)**k-u**k
            out = {}
            for (v,w),n in counts.items():
                for c in range(M):
                    key = ((v+c*u**k)%M,(w+c*delta)%M)
                    out[key] = out.get(key,0)+n
            counts = out
        assert len(counts)*a==M*M
        for v,w in product(range(M),repeat=2):
            assert F(counts.get((v,w),0),M**(h+1))==F(a*int(w%a==0),M*M)
            weights += 1
        # 实仿射插值在两点处分别取 0 和 1，分母整除公共覆盖参数。
        assert F(M,a).denominator==1
        assert tuple(F(t-u,a) for t in (u,u+a))==(0,1)
        images += 1
    # 按 |U| 归一化的四点例子。分别验证径向截断损失和二阶矩下界。
    assert F(8,9)-F(1,8)==F(55,72) and F(55,72)**2>F(1,2)
    assert F(8,9)+2*F(1,18)==1
    clips = 0
    for f in product(range(-6,7),repeat=4):
        chi = [F(a,4) for a in f]
        v = [min(F(1),max(-F(1),a)) for a in chi]
        loss = sum(abs(x-y) for x,y in zip(chi,v))/4
        if sum(map(abs,chi))/4>=F(8,9) and loss<=F(1,8):
            assert sum(map(abs,v))/4>=F(55,72)
            assert sum(x*y for x,y in zip(chi,v))>=sum(y*y for y in v)>2
            clips += 1
    assert clips>0
    print("附录 G 复算",cells,"组核格缩放、",images,"个射流像、",weights,
          "个剩余类权重与",clips,"组截断不等式。")


def positive():
    """附录 H。检验式 (H.6) 的选择、折减得分及式 (H.11) 的槽位恢复。"""
    from math import factorial
    gaps = 0
    for s in (1,2,3,4):
        gamma = F(1,2**s*factorial(s))
        for depths in product(range(8),repeat=s):
            a = max(depths)
            if a==0:
                continue
            # 同一个深度列分别尝试所有合法的指标替换。
            queue = [h for h in range(1,s+1) if depths[h-1]==a]
            while queue:
                h = queue.pop()
                b = depths[h-1]
                larger = [j for j in range(h+1,s+1) if 2*h*depths[j-1]>=b]
                if larger:
                    queue.extend(larger)
                else:
                    k = max(depths[h:],default=0)
                    assert b>=gamma*a and 2*h*k<b
                    assert 2*(b-h*k)>b and b-h*k<=a-k
                    gaps += 1
    scores = 0
    for eps in (F(1,2),F(1,4),F(1,10)):
        delta = eps/(2-eps)
        assert (1-delta)/(1+delta)==1-eps
        for z1,z2,l,t,u in product(range(5),range(5),range(5),(-1,0,1),(-1,0,1)):
            f = (F(z1,4),F(z2,4))
            lam = F(l,4)
            base = (F(1,2),F(1,3))
            actual = (base[0]*(1+t*delta),base[1]*(1+u*delta))
            old = sum((x-lam)*w for x,w in zip(f,actual))/2
            new = sum((x-(1-eps)*lam)*w for x,w in zip(f,base))/2
            assert old<=(1+delta)*new
            if old>0:
                assert new>0
                scores += 1
    # 秩一、两行且本原的整数基。直接由实值舍入取得候选小提升，
    # 在每个单元内比较所有实际有贡献的点，检查投影、余量与剩余类。
    cells = lifts = 0
    for b,M in product((-3,-2,1,4),(1,2,3,5)):
        q = 16*M*abs(b)
        for j in range(q):
            center = F(j,q)
            seen = set()
            for k,t in product(range(-2,3),range(-2,3)):
                loc = center+F(t,2*q)
                p = M*(k+loc)
                beta = tuple(round(x*p) for x in (1,b))
                y = tuple(x*p-n for x,n in zip((1,b),beta))
                if max(map(abs,y))>F(1,4):
                    continue
                e = k-(p/M-center)
                assert abs(e)<=F(1,4)
                beta0 = tuple(n-x*M*k for n,x in zip(beta,(1,b)))
                assert y==tuple(x*M*(center-e)-n for x,n in zip((1,b),beta0))
                seen.add((beta0,beta[1]-b*beta[0],tuple(n%M for n in beta)))
                lifts += 1
            assert len(seen)<=1
            cells += bool(seen)
    assert cells>0 and gaps>0 and scores>0
    print("附录 H 检验",gaps,"条深度选择路径、",scores,"组正得分、",
          cells,"个有贡献的单元及",lifts,"次小提升恢复。")


def lifting():
    """附录 I。一维平移群的势，三角片的最低层和带权维数。"""
    # V(b) = b^d 在一个权为一的坐标上，比较两次差分、群乘法与分解。
    group = 0
    for d,b,x,z in product(range(1,6),range(-4,5),range(-3,4),range(-3,4)):
        V = lambda t: t**d
        U = lambda w,t: V(t)-V(t-w)
        assert U(x,b-z)+U(z,b)==U(x+z,b)
        assert U(x,b+x)+U(-x,b)==0
        assert d*V(b)==b*d*b**(d-1)
        # 以 E(t)=2t^(d-1)、Q(t)=1-t^(d-1) 为两个外因子的多项式坐标。
        e,a = F(x-z,3),F(z,2)
        A = e+x+a
        E = lambda t: 2*t**(d-1)
        Q = lambda t: 1-t**(d-1)
        actual = E(b-a-x)+U(x,b-a)+Q(b)
        separated = E(b-A+e)-V(b-A+e)+Q(b)+V(b-a)
        assert actual==separated
        group += 1
    # 两个一次槽位，严格下三角矩阵仅在第二行第一列有非零项。
    # 以 t=0 为锚点，I(t)=(t,-t)，P(t) 含小振幅扰动。
    frozen = alternatives = 0
    for m,t,h,j in product(range(-2,3),range(-3,4),range(-2,3),range(-2,3)):
        pred = (t,-t)
        eps = F(1,16)
        def residual(c):
            a = c[0]-t-F(h,8)-F(t,64)
            b = c[1]+t-F(j+m*h,8)-F((m-1)*t,64)
            return a,b-m*a
        r0 = -F(h,8),-F(j,8)
        r = residual(pred)
        assert r==(r0[0]-F(t,64),r0[1]+F(t,64))
        assert max(abs(x-y) for x,y in zip(r,r0))<=eps<F(1,12)
        tent = lambda r: max(F(0),1-4*max(map(abs,r)))
        assert abs(tent(r)-tent(r0))<=4*eps
        for u,v in product(range(-2,3),repeat=2):
            if u or v:
                alt = residual((t+u,-t+v))
                i = 0 if u else 1
                assert abs(alt[i]-r[i])>=1 and max(map(abs,alt))>F(1,4)
                alternatives += 1
        frozen += 1
    # 枚举每种可达维数向量的一步变换，不将环境副本的维数计入值空间维数。
    steps = 0
    for j,D in product(range(1,6),range(1,6)):
        states = {(0,)*(j-1)+(D,)}
        weight = lambda r: sum((i+1)*n for i,n in enumerate(r))
        for q in range(j*D):
            out = set()
            for r in states:
                assert sum(r)<=D and weight(r)==j*D-q
                for i,n in enumerate(r):
                    if not n:
                        continue
                    t = list(r)
                    t[i] -= 1
                    if i:
                        t[i-1] += 1
                    assert weight(t)==weight(r)-1 and sum(t)<=sum(r)
                    out.add(tuple(t))
                    steps += 1
            states = out
        assert states=={(0,)*j}
    for s,r in product(range(1,10),range(1,7)):
        eps = F(1,r)
        assert (1-eps/(s+1))**(s+1)>=1-eps
    print("附录 I 核对",group,"组平移与势函数恒等式，",frozen,
          "组固定最低层的估计，排除",alternatives,"个备选元组，复算",steps,"次维数变换。")


if __name__ == "__main__":
    dyadic()
    patches()
    coordinates()
    cut()
    relative()
    forward()
    payoffs()
    active()
    extraction()
    closing()
    symbols()
    shift()
    counting()
    scalar()
    sampling()
    cubical()
    positive()
    lifting()


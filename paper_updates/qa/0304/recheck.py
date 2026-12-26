"""第 304 篇中的有限计数与恒等式实例，不验证一般存在性定理。"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, prod


def plane(q):
    # 竖直方向用 q 表示。
    assert q in (2,3,5,7,11,13,17,19,23,29)
    return {(d,b):frozenset((x,(d*x+b)%q) if d<q else (b,x)
                            for x in range(q)) for d in range(q+1) for b in range(q)}


def min_cover(universe, sets, r):
    for t in range(1,r+1):
        if any(set().union(*sub)==universe for sub in combinations(sets,t)):
            return t
    raise ValueError("缺少覆盖")


def covers():
    # 三部，每部两个顶点。遍历所有非空相交超图和每个允许的颜色选择。
    edges = list(product(range(2),repeat=3))
    n = tests = 0
    for mask in range(1,1<<len(edges)):
        E = [e for j,e in enumerate(edges) if (mask>>j)&1]
        pairs = list(combinations(E,2))
        options = [[i for i in range(3) if u[i]==v[i]] for u,v in pairs]
        if not all(options):
            continue
        n += 1
        stars = [{u for u in E if u[i]==k} for i,k in product(range(3),range(2))]
        tau = min_cover(set(E),stars,3)
        for colors in product(*options):
            comps = []
            for i in range(3):
                cur = [{e} for e in E]
                for (u,v),c in zip(pairs,colors):
                    if c==i:
                        both = [x for x in cur if u in x or v in x]
                        cur = [x for x in cur if x not in both]+[set().union(*both)]
                assert all(len({u[i] for u in x})==1 for x in cur)
                comps.extend(cur)
            assert tau<=min_cover(set(E),comps,3)<=3
            tests += 1
    assert n == 3**4-1
    print("第 1 节核对",n,"个三部相交超图及",tests,"种相应的完全图染色。")


def sets():
    # 在五阶循环群中穷举三个集合。Y 非空时另检验覆盖引理与多重和估计。
    q = 5
    sets = [frozenset(i for i in range(q) if (m>>i)&1) for m in range(1<<q)]
    def sub(X,Y):
        return frozenset((x-y)%q for x in X for y in Y)
    diffs = {(x,y):len(sub(x,y)) for x,y in product(sets,repeat=2)}
    triangles = covers = sums = 0
    for X,Y in product(sets,repeat=2):
        for Z in sets[1:]:
            assert diffs[X,Y]*len(Z)<=diffs[X,Z]*diffs[Z,Y]
            triangles += 1
        if not Y:
            continue
        T = []
        occupied = set()
        for t in sorted(X):
            block = sub({t},Y)
            if occupied.isdisjoint(block):
                T.append(t)
                occupied.update(block)
        assert len(T)*len(Y)<=diffs[X,Y]
        assert X <= sub(T,sub(Y,Y))
        covers += 1
    for Y in sets[1:]:
        Yj = [frozenset({0})]
        for _ in range(4):
            Yj.append(sub(Yj[-1],sub({0},Y)))
        M = F(diffs[Y,Y],len(Y))
        for u,v in product(range(5),repeat=2):
            assert diffs[Yj[u],Yj[v]]<= M**(u+v)*len(Y)
            sums += 1
    print("第 2 节核对三角不等式",triangles,"组、覆盖",covers,"组、多重和",sums,"组。")
    coordinates()


def coordinates():
    # 四步游走的标号及交错和、交错积。对给定起点检验标号恢复路径的唯一性。
    q = 7
    def quot(a,b):
        return (a*pow(b,-1,q))%q
    seenD,seenJ = set(),set()
    for a,b,c,d,e in product(range(1,q),repeat=5):
        D = tuple(v%q for v in (a-b,c-b,c-d,e-d))
        J = quot(a,b),quot(c,b),quot(c,d),quot(e,d)
        assert (D[0]-D[1]+D[2]-D[3])%q == (a-e)%q
        assert quot(J[0]*J[2],J[1]*J[3]) == quot(a,e)
        assert (a,D) not in seenD and (a,J) not in seenJ
        seenD.add((a,D)); seenJ.add((a,J))
    # 将见证与锚点代入相应直线，检查固定锚点时所得直线的数目。
    pencils = [set() for i in range(4)]
    for a,b in product(range(1,q),repeat=2):
        for i,(p,h) in enumerate(zip(((0,1,0),(1,0,0),(1,1,0),(0,0,1)),
                                     ((1,0,-a),(0,1,-b),(1,-1,b-a),(1,-quot(a,b),0)))):
            for x in ((a,b,1),p):
                assert sum(u*v for u,v in zip(h,x))%q==0
            pencils[i].add(tuple(t%q for t in h))
    assert [len(g) for g in pencils]==[6,6,7,6]
    C = 4
    for m in range(10):
        assert 2*C==13*3**m-5
        C = 3*C+5
    for mask in range(1,1<<q):
        E = [i for i in range(q) if (mask>>i)&1]
        t = len(E)
        c = [Counter((x+a*y)%q for x,y in product(E,repeat=2)) for a in range(q)]
        assert sum(n*n for d in c for n in d.values())==q*t*t+t**4-t**3
        assert max(map(len,c))>=F(t**4,t*t+F(t**4,q))>=F(min(t*t,q),2)
    print("第 2 节复算",len(seenD),"条游走的两组标号、四线束坐标、10 项递推及 127 个和集平均计数。")


def pencils():
    # 三阶仿射平面，独立有放回抽取两条删除直线，同时核对忽略单条指定直线时的存留点。
    q = 3
    L = plane(q)
    A = set(product(range(q),repeat=2))
    trials = list(product(L,repeat=2))
    delta = (1-F(1,q))**2
    for x in A:
        assert F(sum(all(x not in L[i] for i in t) for t in trials),len(trials))==delta
    for j,l in L.items():
        survivors = sum(len(l.difference(*(L[i] for i in t if i!=j))) for t in trials)
        assert F(survivors,len(trials))==q*(1-F(q,len(L)))**2
        assert delta*q<=F(survivors,len(trials))<=delta*q+2
    total = 0
    for lines in combinations(L,q):
        covered = set().union(*(L[j] for j in lines))
        # 同时计入有限中心与平行类中心。逐个检查所有使共点数最大的中心。
        groups = [[j for j in lines if x in L[j]] for x in A]
        groups += [[j for j in lines if d==j[0]] for d in range(q+1)]
        R = max(map(len,groups))
        n = {x:sum(x in L[j] for j in lines) for x in A}
        for X in (A,A-L[0,0],L[2,1].union(L[3,0])):
            E = sum(max(n[x]-1,0) for x in X)
            assert E==sum(len(L[j]&X) for j in lines)-len(X&covered)
            count = sum(bool(X&L[i]&L[j]) for i,j in permutations(lines,2))
            assert count==sum(n[x]*(n[x]-1) for x in X)
            for G in groups:
                if len(G)<R:
                    continue
                cross = sum(bool(X&L[i]&L[j]) for i in G for j in lines if j not in G)
                assert cross<=E
                total += 1
    assert F(1,10)-F(1,3)==F(-7,30)
    assert F(1,10)+F(1,3)==F(13,30)
    assert F(1,10)-F(1,4)==F(-3,20)
    for D in range(1,101):
        h = 10*(D+1)
        for k in (F(1,500),F(1,50),F(9,100)):
            assert D-h*(F(1,2)-k/4)<D-F(19,4)*(D+1)<0
            assert D-h*(F(1,2)+k/4)<D-5*(D+1)<0
    print("第 3 节复算两次随机删除、",total,"组线束交点计数及尾界中的指数。")


def domination():
    # 可选边只跨部，枚举全部简单图，证书采用文中的弱支配约定。
    parts = [range(i,i+2) for i in range(0,6,2)]
    pairs = [(u,v) for u,v in combinations(range(6),2) if u//2!=v//2]
    trans = [list(combinations(t,2)) for t in product(*parts)]
    certificates = []
    for size in (1,2,3):
        for I in combinations(parts,size):
            V = set().union(*I)
            for t in range(2*(size-1)+1):
                for T in combinations(V,t):
                    certificates.append((V.difference(T),set(T)))
    count = 0
    for mask in range(1<<len(pairs)):
        nbr = [set() for _ in range(6)]
        for i,(u,v) in enumerate(pairs):
            if (mask>>i)&1:
                nbr[u].add(v)
                nbr[v].add(u)
        if any(all(v not in nbr[u] for u,v in P) for P in trans):
            continue
        count += 1
        assert any(all(nbr[u]&T for u in outside) for outside,T in certificates)
    # 方向泛函与平移后的禁用方程。
    q = 5
    P = set(product(range(q),repeat=2))
    def pi(d,t):
        x,y = t
        return x if d==q else (y-d*x)%q
    for d,e in permutations(range(q+1),2):
        assert {(pi(d,p),pi(e,p)) for p in P}==P
    lines = plane(q)
    for d,b,h in product(range(q+1),P,P):
        # h 等于 v-u，b 是 b_e。
        c = (pi(d,b)+pi(d,h))%q
        avoid = {t for t in P if tuple((x-y-z)%q for x,y,z in zip(t,b,h)) in lines[d,0]}
        assert avoid==lines[d,c] and len(avoid)==q
    for D in (1,2,3):
        C = 2*D**3
        alpha = F(1,2*C)
        J0 = ceil(4*D/alpha+1)
        delta = F(1,2**(J0+1))
        gamma = delta/(2*(alpha+2*C))
        M = F(1)
        for j in range(1,J0+1):
            M = (1-C*alpha)*M-(alpha+2*C)*gamma
            assert M==F(1,2**j)-delta*(1-F(1,2**j))>=delta
    print("第 4 节在 4096 张图中找到并核对",count,"张无独立横截集的图的证书，复算方向泛函、禁用方程及递推下界。")


def two_coordinates():
    # 第 5 节的立方置换、删除曲线和点数期望。
    cross = 0
    for s in (5,11,17,23,29):
        L = plane(s)
        assert {x**3%s for x in range(s)}==set(range(s))
        for d,z in product(range(1,s),range(s)):
            curve = {(x**3%s,y) for x,y in L[d,z]}
            assert len(curve)==s
            for (m,b),line in L.items():
                n = len(curve&line)
                assert n==1 if m in (0,s) else n<=3
                cross += 1
        assert F(s-1,s)**(s-1)>=F(1,4)
    s = 5
    L = plane(s)
    # 每个非零有限方向选一条直线，共 5^4 种选法。
    counts = Counter()
    total = Counter()
    for coeffs in product(range(s),repeat=s-1):
        chosen = [(d,b) for d,b in enumerate(coeffs,1)]
        Y = set(product(range(s),repeat=2)).difference(*(L[k] for k in chosen))
        counts.update((x**3%s,y) for x,y in Y)
        for d,b in product(range(1,s),range(s)):
            remain = L[d,b].difference(*(L[k] for k in chosen if k[0]!=d))
            total[d,b] += len(remain)
            if (d,b) not in chosen:
                assert remain==Y&L[d,b]
    assert len(total)==s*(s-1) and set(total.values())=={s**(s-1)*s*F(s-1,s)**(s-2)}
    assert len(counts)==s*s and set(counts.values())=={s**(s-1)*F(s-1,s)**(s-1)}
    print("第 5 节核对",cross,"对曲线与直线的交点数，以及 625 种删除选择的直线和逐点存留计数。")


def placement():
    # 小规模坐标核对。F_5[T]/(T^3+T+1)，以五进制三位数表示系数。
    # 只放置组 1 和 *，每个非零有限方向删去过原点的直线。
    # 这里只用来检验标号和计数，不要求五点存留或一般随机选择结论。
    s,q = 5,125
    assert all((x**3+x+1)%s for x in range(s))
    Q = range(q)
    base = range(s)
    def digits(i):
        return i%5,(i//5)%5,i//25
    def encode(x,y,z):
        return x%5+5*(y%5)+25*(z%5)
    def add(i,j):
        return encode(*(a+b for a,b in zip(digits(i),digits(j))))
    def mul(i,j):
        x,y,z = digits(i)
        a,b,c = digits(j)
        cubic = y*c+z*b
        quartic = z*c
        return encode(x*a-cubic,x*b+y*a-cubic-quartic,x*c+y*b+z*a-quartic)
    A = [[add(i,j) for j in Q] for i in Q]
    M = [[mul(i,j) for j in Q] for i in Q]
    neg = [r.index(0) for r in A]
    inv = [None]+[r.index(1) for r in M[1:]]
    def direction(p,r):
        x,y = A[p[0]][neg[r[0]]],A[p[1]][neg[r[1]]]
        assert x or y
        return M[y][inv[x]] if x else q
    def intercept(p,d):
        return A[p[1]][neg[M[d][p[0]]]] if d!=q else p[0]
    def line(p,d):
        return d,intercept(p,d)

    # 验证 31 个乘法陪集、额外组及方向重数。
    subs = set(range(1,s))
    subdirs = subs|{0,q}
    cosets = {frozenset(M[x][y] for y in subs) for x in range(1,q)}
    assert len(cosets)==31
    count = Counter(d for S in cosets for d in S)
    assert len(count)==q-1 and set(count.values())=={1}
    axes = {1:{0,q}, '*':{1,2}}
    S = {i:subdirs-axes[i] for i in axes}
    count.update(S['*'])
    assert set(count)==set(range(q+1)) and max(count.values())==2
    assert {d for d in count if count[d]==2}==S[1]&S['*']=={3,4}

    def embed(i,w):
        x,y = w
        return w if i==1 else (A[5][(x+y)%s],A[25][(x+2*y)%s])
    def f(w):
        x,y = w
        return x**3%s,y
    full = list(product(base,repeat=2))
    Y = [w for w in full if bool(w[0])!=bool(w[1])]
    P = {i:{embed(i,w) for w in full} for i in axes}
    assert all(direction(p,r) not in subdirs for p,r in product(P[1],P['*']))
    deletion = set()
    edges = {}
    resources = defaultdict(lambda:defaultdict(set))
    origins = {}
    for i in axes:
        assert len(P[i])==s*s
        assert {direction(p,r) for p,r in combinations(P[i],2)}==subdirs
        slopes = {direction(embed(i,(0,0)),embed(i,(1,t))):t for t in subs}
        assert set(slopes)==S[i]
        blocked = {line(embed(i,w),d) for w,d in product(Y,S[i])}
        assert Counter(d for d,b in blocked)==Counter({d:s-1 for d in S[i]})
        assert not blocked&deletion
        deletion.update(blocked)
        for w in Y:
            p = embed(i,w)
            origins[i,w] = p
            edge = set()
            for d in range(q+1):
                v = (i,d,intercept(f(w),slopes[d])) if d in slopes else (0,d,intercept(p,d))
                resources[v][i].add(f(w))
                edge.add(v)
            assert len(edge)==q+1
            edges[i,w] = frozenset(edge)
    assert len(set(edges.values()))==2*len(Y)
    assert all(a&b for a,b in combinations(edges.values(),2))
    for (tag,d,b),groups in resources.items():
        weight = 0
        for i,W in groups.items():
            if tag or d in axes[i]:
                assert len(groups)==1 and tag in (0,i)
                possible = subs if tag else {0,q}
                assert any(len({intercept(w,t) for w in W})==1 for t in possible)
                weight += 2
            else:
                assert d not in subdirs and len(W)==1
                weight += 1
        assert weight<=2
    # 普通边与例外边相交于基点的连线，普通边之间由仿射平面关联性相交。
    seen = 0
    for p in product(Q,repeat=2):
        if any(intercept(p,d)==b for d,b in deletion):
            continue
        seen += 1
        for k,r in origins.items():
            d = direction(p,r)
            assert (0,d,intercept(p,d)) in edges[k]
    assert seen>0
    for s0 in (5,11,17,23,29):
        assert 2*(s0-1)<2*s0
        assert all(2+(h-1)<=s0 and 5*(h-1)<5*h for h in range(1,s0))
    print("第 6、7 节核对 125 阶域的方向分配、两个组的",len(deletion),
          "条待删直线、",len(edges),"条例外边相交性、逐顶点权重和",seen,"条普通边的连线标号。")


if __name__ == "__main__":
    covers()
    sets()
    pencils()
    domination()
    two_coordinates()
    placement()

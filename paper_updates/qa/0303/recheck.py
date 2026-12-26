"""第 303 篇的有限算例，不检验一般存在性定理。"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, prod
from pathlib import Path


def plane(q):
    # 本脚本只构造素数阶仿射平面。以 q 编码竖直方向。
    assert q in (2, 3, 5, 7, 11, 13, 17, 19, 23)
    return {(d,b):frozenset((x,(d*x+b)%q) if d<q else (b,x)
                            for x in range(q)) for d in range(q+1) for b in range(q)}


def affine_example():
    count = 0
    for q in (2,3,5,7,11):
        L = plane(q)
        A = frozenset(product(range(q),repeat=2))
        E = {x:frozenset(k for k in L if x in L[k]) for x in A}
        assert len(set(E.values())) == q*q
        for e in E.values():
            assert len(e)==q+1 and {d for d,b in e} == set(range(q+1))
        for a,b in combinations(E.values(),2):
            assert len(a & b)==1
            count += 1
        for d in range(q+1):
            assert frozenset().union(*(L[d,b] for b in range(q))) == A
        assert max(map(len,L.values()))*(q-1) < len(A)
        if q<=5:
            assert all(frozenset().union(*(L[i] for i in T)) != A for T in combinations(L,q-1))
    print("第 1 节检查五个素数阶截短平面例，核对",count,"对超边及平行类覆盖。")


def blocks():
    # 四点循环的全部标号。相邻点对恰好是两个相对点对之间的跨块点对。
    for a in permutations(range(4)):
        adj = {frozenset((a[i-1],a[i])) for i in range(4)}
        pairs = [set(a[::2]),set(a[1::2])]
        assert adj == {frozenset(t) for t in product(*pairs)}
        assert all(x not in adj for x in pairs)
        assert len(set().union(*pairs)) == 4
    # 两条同向拆分直线上的指定点数。第三个相容条件禁止同时达到 2 和 1。
    allowed = [(x,y) for x,y in product(range(3),repeat=2) if min(x,y)==0 or max(x,y)<2]
    assert 3*max(x+y for x,y in allowed) < 8
    assert max(2,2*2)+2 < 8
    n = 0
    for q in range(4,101):
        assert q-4+1+4 == q+1
        for B in range(q):
            for a in range(1,10):
                r = F(q*a,10)
                if r<=2*(1+B):
                    continue
                for t in range(int(r/4)+1):
                    assert r>1+t and r>1+B+2*t and 4*t<=r
                    n += 1
    print("第 2 节检查四点分块及平行线束的点数，另复算",n,"组仿射线束不等式。")


def deletion():
    # 对固定 D 与 C 直接计算式 (10) 两侧的有限版本。
    q = 3
    L = plane(q)
    A = set().union(*L.values())
    n = 0
    for b in product(range(q),repeat=q+1):
        D = {(d,i) for d,i in enumerate(b)}
        for m in range(q+1):
            for C in combinations(sorted(set(L)-D),m):
                data = {x:(sum(x in L[l] for l in D),sum(x in L[l] for l in C)) for x in A}
                P = Counter(data.values())
                for k,grp in enumerate((D,C)):
                    incidences = Counter(data[x] for l in grp for x in L[l])
                    assert incidences == Counter({u:u[k]*v for u,v in P.items()})
                n += 1
    # 用两个有限总体的无放回枚举复核目标线上的下降阶乘因子。
    steps = 0
    for nD,m in [(4,0),(4,1),(4,2),(4,3)]:
        for d in range(1,nD+1):
            for a in range(m+1):
                trials = list(product(combinations(range(nD-1),d-1),combinations(range(m),a)))
                for i in range(1,nD+1):
                    for j in range(m+1):
                        count = sum(set(range(i-1))<=set(s) and set(range(j))<=set(t) for s,t in trials)
                        def falling(x,r):
                            return prod(x-k for k in range(r))
                        assert F(count,len(trials)) == (F(falling(d-1,i-1),falling(nD-1,i-1))
                                                        *F(falling(a,j),falling(m,j)))
                        steps += 1
    # 引理 3.3 的数值界，不使用外部稳定性定理。
    for q in range(100,1001):
        beta = q//3
        assert q <= F(3,2)*(q+1)-beta
        assert q*q+100*q+100 <= F(201,100)*q*q
        assert F(201,10000)*q*q < F(2*q*q,81) < F(2,9)*(beta+1)**2
        for z in [F(4,q),F(1,10),F(1,2)]:
            delta = min(z/4,F(1,100))
            assert q-2*delta*q-2 >= (1-z)*q
    print("第 3 节检查",n,"对集合的关联计数、",steps,"组无放回概率及 901 组数值界。")


def candidates():
    # 4 个生成方向各使用两个偏移量，每个恰好使用一次。
    for j,cap in enumerate([0,0,1,2,4]):
        found = []
        for exposed in combinations(range(4),j):
            f = sum(i in exposed and (i+1)%4 in exposed for i in range(4))
            found.append(f)
            if j<4:
                assert 4-j-(3 if f==0 else 4-f) <= int(j==0)
        assert max(found)==cap
    q = 5
    L = plane(q)
    assert q**8 == 390625
    count = 0
    # 竖直方向为目标，生成方向为 0,1,2,3。换比特只是互换各对偏移量。
    def meet(i,a,b):
        return next(iter(L[i,a] & L[(i+1)%4,b]))
    table = [{(a,b):meet(i,a,b) for a,b in product(range(q),repeat=2)} for i in range(4)]
    for t in table:
        assert len(set(t.values()))==q*q
    for a,b,c,d in product(*(t.values() for t in table)):
        if a[0]==b[0]==c[0]==d[0] and len({a,b,c,d})==4:
            count += 1
    ordered = prod(range(q-3,q+1))
    assert count == q*ordered
    mean = F(16*ordered*count,q**8)
    assert mean == 16*q*F(ordered,q**4)**2
    for q in range(2,8):
        missed = sum(q-len(set(x)) for x in product(range(q),repeat=q))
        assert missed == q*(q-1)**q
        assert F(missed,q**q) >= F(q,5)
    print("第 4 节核对 16 个揭示位置子集、五阶域中 390625 种偏移量及 6 个未命中期望。")


def selection():
    # 四个槽位、每个 8 个顶点，每个顶点恰有一个邻点。
    n,L = 4,8
    vertices = list(product(range(n),range(L)))
    def neighbor(v):
        i,a = v
        if a<4:
            return ((i+1)%n,a+4)
        return ((i-1)%n,a-4)
    alpha = F(1,5)
    for v in vertices:
        assert neighbor(neighbor(v)) == v
        r = F(sum(neighbor(w)==v for w in vertices),n*L)
        rate = (alpha-r)/(1-r)
        assert 0 <= rate <= alpha and (1-r)*(1-rate)==1-alpha
        keep = sum((1-rate) for w in vertices if w!=neighbor(v) and w[0]!=v[0])/(n*L)
        assert keep == (1-alpha)-(1-rate)/n
        assert keep <= (1-alpha)*F(n-1,n)
    all_sets = list(product(range(L),repeat=n))
    good = [t for t in all_sets if all(neighbor(v) not in set(enumerate(t)) for v in enumerate(t))]
    assert 0 < len(good) < len(all_sets)
    # 用 3/2 < exp(1/2) 的较强检验。未出现的指定选择的概率为 0。
    checks = 0
    for s in range(n+1):
        for J in combinations(range(n),s):
            c = Counter(tuple(t[i] for i in J) for t in good)
            assert sum(c.values())==len(good)
            assert F(max(c.values()),len(good)) <= F(3,2*L)**s
            checks += L**s
    for q in range(3,101):
        assert F(6*comb(q,3),q**3)==(1-F(1,q))*(1-F(2,q))
    assert F(8,5)-1-2*F(1,8)==F(7,20)
    print("第 5 节复算稀疏化概率、移除槽位后的期望、",checks,
          "个尾阶段指定事件及删除分布比值中的组合因子。")


def local_check():
    for j,exp in enumerate((0,-1,-2,-2,-1)):
        costs = []
        for known in combinations(range(4),j):
            f = sum(i in known and (i+1)%4 in known for i in range(4))
            costs.append(4-j+int(f==0)-1-(4-f))
        assert set(costs)=={exp}
    for b in range(3,101):
        for k in (0,1,2):
            spare = 4*b-2*(b-1)-2*k
            assert spare>0
            if k<2:
                remaining = spare-2*k
                assert remaining==2*b+2-4*k
                assert ceil(F(remaining,3))>=3-k
            else:
                assert 2*(b-1)+2*k == 2*b+2 < 4*b
            assert 5*b-k-b-4*b == -k
    # 共用方向 0 的两条组成直线已知。目标直线为 x=0，子节点的新方向为 1、2、3。
    q = 5
    L = plane(q)
    h = L[q,0]
    counts = Counter()
    def meet(i,a,b):
        return next(iter(L[i,a] & L[(i+1)%4,b]))
    for a,b,c,d,e,f in product(range(q),repeat=6):
        pts = (meet(0,1,a),meet(1,b,c),meet(2,d,e),meet(3,f,2))
        if set(pts)<=h:
            assert pts[0]==(0,1) and pts[3]==(0,2)
            counts[pts[1:3]] += 1
    assert F(sum(counts.values()),q**6)==F(1,q**4)
    assert counts == Counter(product(h,repeat=2))
    print("第 6 节核算条件扩展指数、剩余关联条件数及五阶域中 15625 组子节点偏移量。")


def moments():
    checked = 0
    for q in (2,3):
        L = plane(q)
        A = list(product(range(q),repeat=2))
        for mask in range(1<<len(A)):
            U = {a for i,a in enumerate(A) if (mask>>i)&1}
            m = len(U)
            occ = {k:len(line & U) for k,line in L.items()}
            assert sum(occ.values())==(q+1)*m
            assert sum(x*x for x in occ.values())==m*m+q*m
            V = [sum((occ[d,b]-F(m,q))**2 for b in range(q))/q for d in range(q+1)]
            assert sum(V)*q == q*m-F(m*m,q) <= F(q**3,4)
            assert sum(V)==m-F(m*m,q*q)<=m<=q*q
            checked += 1
    print("附录 A 对两个平面的",checked,"个点集核对仿射矩及按方向求和的恒等式。")


if __name__ == "__main__":
    affine_example()
    blocks()
    deletion()
    candidates()
    selection()
    local_check()
    moments()


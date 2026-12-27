"""第 307 篇。核对有限配置和有限矩阵的恒等式，不验证一般下界或拓扑化归。"""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod, lcm
from functools import cache
from collections import Counter
from pathlib import Path
import re


def rank(rows):
    """对整数矩阵用有理数消元。"""
    basis = {}
    for row in rows:
        row = list(map(F, row))
        for i in sorted(basis):
            if row[i]:
                row = [x-row[i]*y for x,y in zip(row,basis[i])]
        i = next((j for j,v in enumerate(row) if v), None)
        if i is not None:
            basis[i] = [x/row[i] for x in row]
    return len(basis)


def sign(x):
    return (x>0)-(x<0)


def chords():
    # 式 (3.3)。按行列式算两有向弦的交叉符号，再按任意切口的边界序计算。
    points = [(1,0),(0,1),(-1,0),(0,-1)]
    def det(i,j,k):
        x,y = points[i]
        a,b = points[j]
        c,d = points[k]
        return (a-x)*(d-y)-(b-y)*(c-x)
    count = 0
    for i,j,k,h in permutations(range(4)):
        s = det(i,j,k)
        crossing = sign(det(i,j,h)) if s*det(i,j,h)<0 else 0
        for cut in range(4):
            val = sum((1 if p==j else -1)*(1 if q==h else -1)*sign((q-cut)%4-(p-cut)%4)
                      for p in (i,j) for q in (k,h))
            assert val==2*crossing
            count += 1
    print("有向弦和切口",count)


def weights(t):
    return [F(1,prod(v-u for u in t if u!=v)) for v in t]


def d(n):
    return (n//2)*((n-1)//2)


def subspaces():
    # 取实平面中的零空间、三个不同方向和全空间。
    spaces = ((), ((1,0),), ((0,1),), ((1,1),), ((1,0),(0,1)))
    @cache
    def intersection(a,b):
        return len(a)+len(b)-rank(a+b)

    @cache
    def per_space(U,Z):
        # 在 Z 的系数坐标中对每个 P(t_i) 属于 U_i 施加线性约束。
        # 追加在 t 处的求值行，秩的增量即为受约束空间的像的维数。
        nodes = (1,3,7)
        previous = 0
        K,A = [],[]
        for h in range(3):
            def rows(t,ann):
                return [tuple(t**a*(x*c+y*b) for a in range(h+1) for x,y in Z)
                        for c,b in ann]
            system = []
            for t,u in zip(nodes,U):
                ann = spaces[-1] if not u else () if len(u)==2 else ((u[0][1],-u[0][0]),)
                system.extend(rows(t,ann))
            rank0 = rank(system)
            size = len(Z)*(h+1)-rank0
            K.append(size-previous)
            previous = size
            def image(t):
                return rank(system+rows(t,spaces[-1]))-rank0
            assert image(0)==K[-1]
            A.append(list(map(image,nodes)))
        assert sum(K)==sum(intersection(u,Z) for u in U)
        return K,A

    allowed = [(u,v) for u,v in product(spaces,repeat=2) if not intersection(u,v)]
    total = sharp = 0
    for family in product(allowed,repeat=3):
        U,V = zip(*family)
        K,A = per_space(U,spaces[-1])
        delta = [v-u for u,v in zip([0]+K,K)]
        assert min(delta)>=0
        val = 0
        for h in range(3):
            indices = [per_space(U,v)[0][h] for v in V]
            assert all(A[h][j]<=K[h]-indices[j] for j in range(3))
            assert sum(indices)<=sum(i*delta[i] for i in range(h+1))
            val += sum(indices)
        assert val==sum(intersection(u,v) for u,v in product(U,V))
        assert val<=4
        total += 1
        sharp += val==4
    assert sharp>0
    print("子空间族",total,"组，等号",sharp,"组")


def detector(s):
    # 矩阵乘以同一非零常数，将拉格朗日权重化为整数。
    n = 2*s+1
    N = range(n)
    nodes = [(-1)**i*(i+1) for i in N]
    w = weights(nodes)
    scale = lcm(*(x.denominator for x in w))
    w = [int(x*scale) for x in w]
    for k in range(n-1):
        assert sum(y*x**k for x,y in zip(nodes,w))==0
    L = list(product(range(s),repeat=2))
    pairs = list(product(N,repeat=2))
    def vec(p,q):
        return [nodes[p]**a*nodes[q]**b for a,b in L]
    def column(p,q):
        v = vec(p,q)
        z = (nodes[p]-nodes[q])*w[p]*w[q]
        return [a*b*z for a,b in product(v,repeat=2)]
    B = {key:column(*key) for key in pairs}
    m = s*s
    def matrix(A):
        return [A[j:j+m] for j in range(0,m*m,m)]
    for p,q in pairs:
        assert rank(matrix(B[p,q]))==(p!=q)
    for i in N:
        for rows in ([B[i,k] for k in N],[B[k,i] for k in N]):
            assert not any(map(sum,zip(*rows)))
    def Phi(H):
        terms = [[v*z for v in B[p,q]] for (p,q),z in H.items() if z]
        return matrix(list(map(sum,zip(*terms)))) if terms else [[0]*m for _ in range(m)]
    grid = [(p,q) for p,q in pairs if q<p<=s or s<p<q]
    assert len(grid)==m and rank([vec(p,q) for p,q in grid])==m
    original = Phi({(p,q):sign(q-p) for p,q in pairs})
    reduced = Phi({(p,q):-2 if p<=s else 2 for p,q in grid})
    assert original==reduced
    # 3、5 个节点取全部次序，7、9 个节点取循环次序及其反序，并加入奇偶重排。
    if n<7:
        orders = list(permutations(N))
    else:
        cyclic = [tuple((i+j)%n for i in N) for j in N]
        orders = cyclic+[seq[::-1] for seq in cyclic]+[tuple(list(N)[::2]+list(N)[1::2])]
    for order in orders:
        r = {x:i for i,x in enumerate(order)}
        S = {(p,q):sign(r[q]-r[p]) for p,q in pairs}
        assert rank(Phi(S))==m
    print("节点数",n,"检验线性序",len(orders),"个，秩",m)
    return Phi,grid


def axes():
    # 使用斜率和行列式确定实际的直线段交叉和两个端点的局部符号。
    experiments = cycles = even = 0
    for s in range(1,5):
        n = 2*s+1
        Phi,grid = detector(s)
        N = range(n)
        for m in range(3,8):
            M = range(m)
            a = [(-1)**i*2**i for i in M]
            b = [(-1)**p*3**p for p in N]
            E = list(product(M,N))
            def local(x,y):
                # 从水平向右射线开始的逆时针序。这里 y 均非零。
                return y<0,-F(x,y)
            def J2(e,f):
                i,p = e
                k,q = f
                if e==f:
                    return 0
                if i==k:
                    u,v = local(b[p],-a[i]),local(b[q],-a[k])
                    return 1 if u<v else -1
                if p==q:
                    u,v = local(-b[p],a[i]),local(-b[q],a[k])
                    return 1 if u<v else -1
                det = a[i]*b[q]-b[p]*a[k]
                if det==0:
                    return 0
                t = F((a[i]-a[k])*b[q],det)
                h = F((a[i]-a[k])*b[p],det)
                if 0<t<1 and 0<h<1:
                    point = t*b[p],(1-t)*a[i]
                    assert point==(h*b[q],(1-h)*a[k])
                    points[point] += 1
                    return 2*sign(det)
                return 0
            points = Counter()
            J = {(e,f):J2(e,f) for e,f in product(E,repeat=2)}
            assert len(points)==d(m)*d(n) and set(points.values())=={2}
            assert all(J[e,f]==-J[f,e] for e,f in J)
            basis = [{(i,p):1,(0,0):1,(i,0):-1,(0,p):-1}
                     for i,p in E if i and p]
            for u,v in product(basis,repeat=2):
                assert sum(x*y*J[e,f] for e,x in u.items() for f,y in v.items())==0
                cycles += 1
            R = {}
            total = 0
            for i,k in product(M,repeat=2):
                block = {(p,q):J[(i,p),(k,q)] for p,q in product(N,repeat=2)}
                A = R[i,k] = Phi(block)
                r = rank(A)
                if i==k:
                    assert r==d(n)
                else:
                    assert r<=sum(abs(v)==2 for v in block.values())
                    total += r
                for j,l in product(range(d(n)),repeat=2):
                    assert A[j][l]==R[i,0][j][l]+R[0,k][j][l]-R[0,0][j][l]
            assert 2*d(m)*d(n)<=total<=2*len(points)
            experiments += 1
    for n in range(4,101,2):
        assert n*d(n-1)==(n-2)*d(n)
        even += 1
    print("坐标轴构造",experiments,"组，四圈有序对",cycles,"偶数删点恒等式",even,"组")


def figures():
    """直接从两个版本的图形源码读取图 2 的点及消去行列，核对式 (4.1)。"""
    for src in ("original/0307/build", "translated/0307"):
        base = Path(__file__).resolve().parents[2]/src/"figures"
        tex = (base/"triangular-grid.tex").read_text(encoding="utf-8")
        data = re.findall(r"\\foreach \\p/\\q in \{([0-9/,]+)\}", tex)
        assert len(data)==2 and r"(\q,\p) circle (2.6pt)" in tex
        lower,upper = [[tuple(map(int,t.split("/"))) for t in v.split(",")] for v in data]
        def pattern(s):
            r = range(1,2*s+2)
            return ({(i,j) for i,j in product(r,repeat=2) if j<i<=s+1},
                    {(i,j) for i,j in product(r,repeat=2) if s+1<i<j})
        assert len(lower)+len(upper)==9 and (set(lower),set(upper))==pattern(3)
        assert "(.5,4)--(3.5,4)" in tex and "(1,1.5)--(1,3.5)" in tex
        survived = [(p,q) for p,q in lower+upper if p!=4 and q!=1]
        order = [5,6,7,2,3]
        swapped = {(order.index(q)+1,order.index(p)+1) for p,q in survived}
        assert len(survived)==4 and swapped==set.union(*pattern(2))
        chord = (base/"chord-pairing.tex").read_text(encoding="utf-8")
        assert "(-1.15,0)--(1.15,0)" in chord and "(0,-1.15)--(0,1.15)" in chord
        endpoints = re.findall(r"\\node\[(left|right|below|above)\] at \([^)]*\) \{\$([+-]1)\$\};", chord)
        assert endpoints==[("left","-1"),("right","+1"),("below","-1"),("above","+1")]
        for y,tag in ((".24","+1"),("-.24","-1")):
            assert f"(.08,{y})--(1.4807,{y})" in chord
            assert f"$T={tag}$" in chord
    print("两版图 1 的有向弦和位移，图 2 的 9 个点以及消去、换序后的 4 个点")


if __name__ == "__main__":
    chords()
    subspaces()
    axes()
    figures()

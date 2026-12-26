"""第 306 篇的有限实例。使用整数、分数，未证明一般最优性或拓扑化归。"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod, lcm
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
    # 式 (2.2)。按行列式算两有向弦的交叉符号，再按任意切口的边界序计算。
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


def detector():
    runs = entries = 0
    for s in range(2,6):
        N = 2*s
        for t in (list(range(N)), [(-1)**i*(i+1)**2 for i in range(N)],
                  list(range(1,N,2))+list(range(0,N,2))):
            w = weights(t)
            for i in range(N-1):
                assert sum(x**i*y for x,y in zip(t,w))==0
            def K(p,q):
                return -1 if q<p<s else 1 if s<=p<q else 0
            pairs = list(product(range(N),repeat=2))
            L = [(p,q) for p,q in pairs if K(p,q)]
            assert len(L)==s*(s-1)
            first = list(product(range(s),range(s-1)))
            second = [(j,i) for i,j in first]
            def evals(basis):
                return [[t[p]**a*t[q]**b for a,b in basis] for p,q in L]
            assert rank(evals(first))==rank(evals(second))==len(L)
            # 两个矩形中的所有基配对都由下列混合矩给出。
            M = {}
            for a,b in product(range(N-2),repeat=2):
                def term(p,q):
                    return w[p]*w[q]*(t[p]-t[q])*t[p]**a*t[q]**b
                val = sum(sign(q-p)*term(p,q) for p,q in pairs)/2
                assert val==sum(K(p,q)*term(p,q) for p,q in L)
                M[a,b] = val
            matrix = [[M[a+c,b+d] for a,b in first] for c,d in second]
            assert rank(matrix)==len(L)
            entries += len(L)**2
            runs += 1
    print("双三角形与次序配对",runs,"组，共",entries,"个矩阵元")


def upper(n,e):
    return sum(e)%n < n//2


def Z(n):
    return prod((n-i)//2 for i in range(4))//4


def crosses(n,e,f):
    i,j = e
    k,h = f
    return upper(n,e)==upper(n,f) and (i<k<j<h or k<i<h<j)


def lower():
    # 双页模型取每条边从小标号指向大标号。圆弧与顶点小圆周的交点
    # 在书脊方向上的相对坐标正比于 1/(v-w)，其中 v 是另一个端点。
    cycles = 0
    for s in (2,3,4):
        n = 2*s+1
        vertices = range(n)
        edges = list(combinations(vertices,2))
        def ray(w,e):
            v = sum(e)-w
            return (0,-F(1,v-w)) if upper(n,e) else (1,F(1,v-w))
        def J2(e,f):
            if e==f:
                return 0
            common = set(e)&set(f)
            if common:
                w, = common
                return (1 if e.index(w)==f.index(w) else -1)*(1 if ray(w,e)<ray(w,f) else -1)
            if crosses(n,e,f):
                return 2*sign(f[0]-e[0])*(1 if upper(n,e) else -1)
            return 0
        J = {(e,f): J2(e,f) for e,f in product(edges,repeat=2)}
        assert all(J[e,f]==-J[f,e] for e,f in J)
        triangles = [{(0,i):1,(i,j):1,(0,j):-1} for i,j in combinations(range(1,n),2)]
        for z,u in product(triangles,repeat=2):
            assert sum(x*y*J[e,f] for e,x in z.items() for f,y in u.items())==0
            cycles += 1
        T = [(e,f) for e,f in J if J[e,f] and not set(e)&set(f)]
        assert len(T)==2*Z(n)
        t = [(-1)**i*(i+2) for i in vertices]
        w = weights(t)
        factor = lcm(*(v.denominator for v in w))
        w = [int(v*factor) for v in w]
        def sym(x,y):
            return [x**a*y**b+(x**b*y**a if a!=b else 0)
                    for a in range(s-1) for b in range(a,s-1)]
        rows,coeff = [],[]
        for e,f in T:
            x,u,y,v = nodes = [t[i] for i in e+f]
            row = [a*b for a,b in product(sym(x,u),sym(y,v))]
            assert len(row)==comb(s,2)**2
            rows.append(row)
            delta = prod(a-b for a,b in combinations(nodes,2))
            coeff.append(J[e,f]*prod(w[i] for i in e+f)*delta)
        assert rank(rows)==Z(n) and all(coeff)
        A = dict(zip(T,coeff))
        assert all(A[e,f]==-A[f,e] for e,f in T)
        for p,q in product(zip(*rows),repeat=2):
            assert sum(a*x*y for a,x,y in zip(coeff,p,q))==0
        print("阶数",n,"有序对",len(T),"求值秩",Z(n))
    print("基本圈有序对",cycles)


def two_pages():
    # 检查图 3 的实际横坐标、半圆归属和交点坐标（纵坐标取平方）。
    for source in ("original/0306/build","translated/0306"):
        f = Path(__file__).resolve().parents[2]/source/"figures/two-page.tex"
        s = f.read_text(encoding="utf-8")
        def pairs(a):
            return [tuple(map(F,p.split("/"))) for p in a.split(",")]
        positions = dict(pairs(re.search(r"\\def\\positions\{([^{}]+)\}",s)[1]))
        arcs = re.findall(r"\\foreach \\a/\\b in \{([^{}]+)\}",s)
        assert len(arcs)==3
        for top,actual,count in [(True,pairs(arcs[0])+pairs(arcs[1]),2),
                                 (False,pairs(arcs[2]),7)]:
            expected = [(positions[i],positions[j]) for i,j in combinations(range(7),2)
                        if upper(7,(i,j))==top]
            assert sorted(actual)==sorted(expected)
            intersections = []
            for (a,b),(c,d) in combinations(actual,2):
                if a+b==c+d:
                    continue
                x = (a*b-c*d)/(a+b-c-d)
                h = (x-a)*(b-x)
                assert h==(x-c)*(d-x)
                if h>0:
                    intersections.append((x,h))
            assert len(intersections)==len(set(intersections))==count
        assert pairs(arcs[1])==[(positions[i],positions[j]) for i,j in [(0,2),(1,6)]]
    print("两版图 3 各核对 21 条边和 2、7 个交叉点")


def gaps():
    trials = 0
    for n in range(3,37):
        m = n//2
        assert Z(n)==(m*m*(m-1)**2 if n%2 else m*(m-1)**2*(m-2))//4
        direct = sum(upper(n,(i,k))==upper(n,(j,h)) for i,j,k,h in combinations(range(n),4))
        assert direct==Z(n)
        B = lambda k:k*(k-1)*(n-k-1)*(n-k-2)
        assert B(m)==4*direct
        total = 0
        for k in range(2,n-1):
            R = {r for r in range(n) if upper(n,(r,))==upper(n,(r+k,))}
            assert len(R)==n-2*min(k,n-k)
            val = sum((2*a+g1+g2)%n in R for a,g1,g2 in
                      product(range(n), range(1,k), range(1,n-k)))
            assert val==(k-1)*(n-k-1)*len(R)
            assert B(k)-B(k-1)==2*(k-1)*(n-k-1)*(n-2*k)
            total += val
            trials += 1
        assert total==4*direct
    print("双页计数 3 至 36 阶，间距与奇偶性",trials,"组")


if __name__ == "__main__":
    chords()
    detector()
    lower()
    two_pages()
    gaps()

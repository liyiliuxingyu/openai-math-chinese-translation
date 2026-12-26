"""第 302 篇若干有限模型与初等不等式复算，不作为一般证明的验证。"""
from fractions import Fraction as F
from itertools import product, combinations
from math import floor, ceil, gcd, lcm, comb, isqrt
from collections import Counter, defaultdict
from pathlib import Path
from math import prod
import re


def signs():
    n = 0
    for c, x1, x2, x3, x4 in product((-1, 1), repeat=5):
        single = [1 + c * u * x1 * x2 for u in (-1, 1)]
        pair = [v * (1 + c * u * x3 * x4) for u, v in zip((-1, 1), single)]
        assert sum(single) == 2
        assert sum(pair) == 2 * (1 + x1 * x2 * x3 * x4)
        n += 1
    assert comb(13, 3) == 286 and 22 < 286
    assert all(count < comb(22, d) for count, d in zip((3, 6, 4), (4, 5, 6)))
    print("第 1 节复算", n, "组单双面符号平均及四个度数阈值。")


def source_text(name):
    f = Path(__file__).resolve()
    if f.name == "recheck.py":
        p = f.parents[2] / "original" / "0302" / "build"
    else:
        p = f.parent / "original302" / "build"
    return (p / "sections" / (name + ".tex")).read_text(encoding="utf-8")


def complex_data():
    raw = source_text("complex")
    tables = re.findall(r"\\midrule(.*?)\\bottomrule", raw, re.S)
    assert len(tables) == 2
    def rows(s):
        return [x.split("&") for x in "".join(s.replace(r"\addlinespace", "").split()).split(r"\\") if x]
    faces, neighbors, bits = [], [], []
    for row in rows(tables[0]):
        assert len(row) == 8 and int(row[0]) == len(faces)
        faces.append(tuple(map(int, row[1:4])))
        neighbors.append(tuple(map(int, row[4:7])))
        bits.append(tuple(map(int, row[7])))
        assert len(bits[-1]) == 3 and set(bits[-1]) <= {0, 1}
        assert tuple(sorted(set(faces[-1]))) == faces[-1] and set(faces[-1]) <= set(range(13))
    assert len(set(faces)) == len(faces) == 22
    edges = defaultdict(list)
    for j, face in enumerate(faces):
        for e in combinations(face, 2):
            edges[e].append(j)
    assert len(edges) == 33 and all(len(t) == 2 for t in edges.values())
    for j, face in enumerate(faces):
        for e, l in zip(combinations(face, 2), neighbors[j]):
            assert sorted((j, l)) == edges[e]
    return faces, edges, bits, rows(tables[1])


def refine(adj, colors):
    labels = {}
    counts = [(c, tuple(sorted(colors[y] for y in adj[x]))) for x, c in enumerate(colors)]
    return [labels.setdefault(t, len(labels)) for t in counts]


def complex_check():
    faces, edges, bits, orders = complex_data()
    delta = {e:sum(u != v for u, v in zip(bits[j], bits[l])) for e, (j, l) in edges.items()}
    assert min(delta.values()) >= 1 and delta[0, 2] == 3 and edges[0, 2] == [2, 3]
    assert len(orders) == 6
    for (pos, value, s, t), (k, v) in zip(orders, product(range(3), range(2))):
        assert (int(pos), int(value)) == (k+1, v)
        js, points = [list(map(int, a.strip("$").split(","))) for a in (s, t)]
        assert len(js) == 11 and len(points) == 10
        assert sorted(js) == [j for j, b in enumerate(bits) if b[k] == v]
        seen = set(faces[js[0]])
        for idx, (j, u) in enumerate(zip(js[1:], points), 1):
            assert set(faces[j]) - seen == {u}
            assert any(len(set(faces[j]) & set(faces[l])) == 2 for l in js[:idx])
            seen.add(u)
        assert seen == set(range(13))
    adj = [set() for _ in range(13)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    signature = [(len(a), *(sum(len(adj[y]) == d for y in a) for d in (4, 5, 6))) for a in adj]
    assert Counter(map(len, adj)) == {4:3, 5:6, 6:4}
    assert [(x, y) for x, y in combinations(range(13), 2) if signature[x] == signature[y]] == [
        (4, 10), (6, 7), (8, 12)]
    arr = source_text("complex").split(r"\hline", 1)[1].split(r"\end{array}", 1)[0]
    cells = [int(x) for x in re.findall(r"\d+", arr)]
    assert len(cells) == 65
    assert sorted(tuple(cells[i:i+5]) for i in range(0, len(cells), 5)) == [
        (i, *s) for i, s in enumerate(signature)]
    g = [set() for _ in range(35)]
    for j, face in enumerate(faces, 13):
        for u in face:
            g[u].add(j)
            g[j].add(u)
    assert sum(map(len, g)) == 132 and list(map(len, g[:13])) == list(map(len, adj))
    colors = [0]*13 + [1]*22
    sizes = []
    for _ in range(35):
        colors = refine(g, colors)
        sizes.append((len(set(colors[:13])), len(set(colors[13:]))))
        if len(set(colors)) == 35:
            break
    assert sizes[-1] == (13, 22)
    print("第 2 节复算 22 面、33 点对、66 个邻面表项和 6 种次序。比特差数", dict(Counter(delta.values())),
          "，每轮点、面颜色数", sizes)


def kernel_check():
    faces, edges, _, _ = complex_data()
    corners = [(i, j) for j, face in enumerate(faces) for i in face]
    U = {e:set(product(e, js)) for e, js in edges.items()}
    M = {}
    theta = F(2, 5)
    weights = {}
    for k in corners:
        p, q = [a for a in U.values() if k in a]
        assert p & q == {k} and len(p ^ q) == 6
        M[k] = p | q
        weights[k] = -1 if k == (0, 0) else 1
    for group in U.values():
        assert set.intersection(*(M[k] for k in group)) == group
    # 把公共角放到第七位。直接求和后用整数变换核对两分支上的全部符号单项式。
    n = 0
    for sig in (1, -1):
        def chi(x):
            return (-1)**x.bit_count()
        def chi_sum(d, s):
            a = [5 + 2*s*chi(x & 63) for x in range(1 << d)]
            assert min(a) > 0
            return [sum(t*chi(x & i) for x,t in enumerate(a)) for i in range(1 << d)]
        plus, minus = chi_sum(7, sig), chi_sum(6, -sig)
        assert plus[0] == 640 and minus[0] == 320
        for x, y in product(range(128), repeat=2):
            z, u = x ^ y, x | y
            a = F(plus[z], 1280) + (F(minus[z], 640) if u < 64 else 0)
            target = F(z == 0, 2) + sig*theta*(z == 63)/2
            if u < 64:
                target += F(z == 0, 2) - sig*theta*(z == 63)/2
            assert a == target
            if not (x & y) and u:
                assert a == 0
            if x == 71 and y == 120:
                assert a == sig*theta/2
            n += 1
    assert prod(s*theta/2 for s in weights.values()) == -(theta/2)**66
    # 对保持两侧且仅改动一个顶点的映射测试得分。允许重合与不保边。
    g = [[] for _ in range(35)]
    for x,j in corners:
        g[x].append(13+j)
        g[j+13].append(x)
    colors = [0]*13 + [1]*22
    competitors = [(x,y) for x,y in product(range(35),repeat=2) if x != y and colors[x] == colors[y]]
    first = {}
    for t in range(4):
        hist = [Counter(colors[u] for u in ns) for ns in g]
        def score(f):
            return sum(-sum(z*z for z in hist[f[u]].values()) +
                       2*sum(hist[f[u]][colors[f[v]]] for v in adj) for u,adj in enumerate(g))
        best = score(list(range(35)))
        for x,y in competitors:
            if (x,y) in first:
                continue
            assert colors[x] == colors[y]
            f = list(range(35))
            f[x] = y
            gap = sum((hist[x][i] - hist[y][i])**2 for i in set(colors))
            assert gap == best-score(f)
            if gap:
                first[x,y] = t+1
        colors = refine(g, colors)
    assert len(first) == 618
    assert comb(35,2) == 595
    for eps, t0, t1 in product((F(1,10), F(1,3), F(2,5)), (-1,-2), (-3,0,5)):
        w = (1+eps**13*t0)*(1+eps**22*t1)
        assert w == 1+eps**13*(t0+eps**9*t1+eps**22*t0*t1) < 1
    print("第 3 节核对 33 个支集交、", n, "个重叠矩与 618 个单点改动的首次失分，另核对稀释乘积和碰撞常数。")


def b(n):
    return n*(n+1)//2


def planes(q):
    # 以行最简形列举四维空间内的二维子空间。
    for i, j in combinations(range(4), 2):
        free = [(k, r) for k, pivot in enumerate((i,j)) for r in range(pivot+1,4) if r != j]
        for values in product(range(q), repeat=len(free)):
            basis = [[0]*4 for _ in range(2)]
            basis[0][i] = basis[1][j] = 1
            for (k,r),v in zip(free,values):
                basis[k][r] = v
            yield tuple(map(tuple, basis))


def pairing(x, y, q, sign=-1):
    return (x[0]*y[2]+x[1]*y[3]+sign*(x[2]*y[0]+x[3]*y[1]))%q


def transverse_check():
    n, pairs, matches = 0, 0, 0
    for q in (3, 5, 7):
        sub = list(planes(q))
        assert len(sub) == (q**4-1)*(q**4-q)//((q**2-1)*(q**2-q))
        split = [p for p in sub if not any(pairing(x, y, q, 1) for x in p for y in p)]
        assert len(split) == 2*(q+1)
        n += len(sub)
        def det(a):
            x,y,z = a
            return (x*z-y*y)%q
        squares = {x*x % q for x in range(1,q)}
        def chi(x):
            return 0 if x%q == 0 else 1 if x%q in squares else -1
        # 对称二阶矩阵秩一时，选非零对角元即可得到商型的符号。
        def sign(a):
            assert det(a) == 0 and any(a)
            return chi(a[0] or a[2])
        forms = list(product(range(q), repeat=3))
        layer = [a for a in forms if not det(a) and any(a)]
        assert len(layer) == q*q-1 and sum(map(sign, layer)) == 0
        for B in forms:
            d = det(B)
            if not d:
                continue
            x,y,z = B
            for A in layer:
                a,t,c = A
                C = tuple((u-v)%q for u,v in zip(A,B))
                # A adj(B) A 和 det(B) A
                R = (a*a*z-2*a*t*y+t*t*x, a*t*z-(a*c+t*t)*y+t*c*x, t*t*z-2*t*c*y+c*c*x)
                assert (not det(C)) == all((u-d*v)%q == 0 for u,v in zip(R,A))
                pairs += 1
                if not det(C):
                    assert chi(d) == chi(-1)*sign(A)*sign(C)
                    matches += 1
    for r in range(1,101):
        assert r*(r-1)//2-b(2*r)+3*b(r) == r*r-b(2*r)+2*b(r) == 0
        for k in range(2*r+1):
            assert k*(2*r-k)+b(k)-b(2*r) == -b(2*r-k)
    print("第 4 节检查", n, "个平面、", pairs, "次投影判据、", matches, "次符号匹配及三类指数恒等式。")


def lagrangians(q):
    result = []
    for u, v in planes(q):
        if not pairing(u,v,q):
            result.append(frozenset(tuple((i*x+j*y)%q for x,y in zip(u,v))
                                    for i,j in product(range(q),repeat=2)))
    assert len(result) == len(set(result)) == (q+1)*(q*q+1)
    return result


def orbit_check():
    pairs = 0
    for q in (3,5):
        lag = lagrangians(q)
        hits = Counter(v for L in lag for v in L if any(v))
        assert len(hits) == q**4-1 and set(hits.values()) == {q+1}
        for A in lag:
            assert Counter(len(A & B) for B in lag) == {1:q**3, q:q*(q+1), q*q:1}
        pairs += len(lag)**2
        chart = {L for L in lag if all(x or y or not (z or w) for x,y,z,w in L)}
        assert len(chart) == q**3
        for a,d,c in product(range(q),repeat=3):
            assert frozenset((x,y,(a*x+d*y)%q,(d*x+c*y)%q)
                             for x,y in product(range(q), repeat=2)) in chart
    checks = 0
    for D in range(1,26):
        for c in range(D+1):
            d = D-c
            assert 2*D*c-(3*c*c-c)//2+3*(-D*c+comb(c,2)) == -(D+1)*c
            for i in range(d+1):
                for j in range(d-i+1):
                    for k in range(d-i-j+1):
                        s = i,j,k
                        a = sum(s)
                        cost = 2*d*a-(3*a*a-a)//2+a*a-sum(u*u for u in s)
                        cost += sum(-d*(a-u)+comb(a-u,2) for u in s)
                        assert cost == -sum(map(b,s))
                        checks += 1
    print("第 5 节枚举", pairs, "对拉格朗日子空间，检查矩阵坐标图、直线包含数及", checks, "组指数消去。")


def planted_check():
    # 四维辛空间中的两种方式逐点计算三点的中心积分。
    q = 3
    lag = lagrangians(q)
    hits = [[j for j,X in enumerate(lag) if len(X & Y)==q] for Y in lag]
    L = len(lag)
    m = q*(q+1)
    assert all(len(s)==m for s in hits)
    freq = Counter(t for s in hits for t in product(s, repeat=3))
    assert sum(freq.values()) == L*m**3
    masks = [sum(1<<i for i in s) for s in hits]
    for i,j,k in product(range(L), repeat=3):
        count = (masks[i] & masks[j] & masks[k]).bit_count()
        assert F(count,L)*F(L,m)**3 == F(freq[i,j,k],L*m**3)*L**3
    # V 取一维公共子空间，三对交各另有一条方向。
    # 每个限制型除公共系数之外的系数可以独立指定。
    for q in (3,5,7):
        image = Counter(((y-z)%q, (z-x)%q, (x-y)%q)
                        for x,y,z in product(range(q),repeat=3))
        assert set(image) == {v for v in product(range(q),repeat=3) if not sum(v)%q}
        assert set(image.values()) == {q}
    steps = 0
    for r in range(1,41):
        D = 2*r
        for c in range(D+1):
            for u in range(min(c,r)+1):
                assert u*(c-u)-D*u+comb(u,2) == -u*(D-c)-b(u)
                assert 3*(b(r)-b(r-u))-u*(D-c)-b(u) == (r+c+1)*u-2*u*u
            pts = [(p,b(c)-p*p-b(c-p)) for p in range((c+1)//2,min(c,r)+1)]
            assert max(v for _,v in pts) == pts[0][1] == b(c//2)
            for (p,v),(_,w) in zip(pts,pts[1:]):
                assert w-v == c-3*p-1 < 0
            steps += len(pts)
    print("第 6 节核对", L**3, "个有序三元组的密度比、三个素域上的公共限制与", steps, "组双点参数。")


def tail_check():
    # 只检查以下必要约束，不假设元组均可由几何配置实现。
    checks = Counter()
    for r in range(1, 5):
        D = 2*r
        triples = [[] for _ in range(D+1)]
        for x in product(range(D+1), repeat=3):
            if sum(x) <= D:
                triples[sum(x)].append(x)
        for c in range(D+1):
            d = D-c
            for s in sum(triples[:d+1], []):
                h = c+max(s)
                C = (D+1)*c+sum(map(b,s))
                slack = 12*C-4*sum(b(c+x) for x in s)-24*b(h//2)
                assert slack >= max(0,h*h-2*h)
                if not slack:
                    assert not c and tuple(sorted(s)) in [(0,0,0),(0,0,2)]
                checks["two"] += 1
            for u in range(min(c,r)+1):
                if r-u > d:
                    continue
                z = 2*u-c
                assert z == d-2*(r-u)
                for p in sum(triples[:d+1], []):
                    P = sum(p)
                    for t in product(*(range(min(x+z,d-P)+1) for x in p)):
                        T = sum(t)
                        if T+P > d:
                            continue
                        s = [x+y for x,y in zip(p,t)]
                        n = [2*x-y for x,y in zip(p,t)]
                        C = (D+1)*c+sum(map(b,s))
                        for v in range(min(p)+z+1):
                            w = (d-3*z)//2-P+v
                            if w < 0:
                                continue
                            g = ((r+c+1)*u-2*u*u+sum(map(b,s))-z*P-sum(x*x for x in p)
                                 -v*w-sum(map(b,t))+b(v))
                            # 用 12 倍整数运算直接比较 S、Q 以及 Ad+R。
                            S = 6*C-2*sum(b(c+x) for x in s)-12*g
                            Q = (3*(c*(d+z)-z*d+2*z*z)+2*sum(x*x for x in n)
                                 +12*z*P-2*c*(P+T)+12*v*w-6*v*v)
                            assert S == Q-3*c-6*z-2*(2*P-T)-6*v
                            assert 342*Q >= 12*(P*P+T*T+z*z)
                            R = (3*(c*(z-1)-2*z+2*z*z)+2*sum(x*(x-1) for x in n)
                                 +12*z*P-2*c*(P+T)-6*(3*z+2*P)*v+6*v*(v-1))
                            assert S == 6*(c-u+v)*d+R
                            if u==c and not v:
                                assert S == 9*c*(c-1)+2*sum(x*x+(c-1)*x for x in n)+6*c*P
                                assert S >= 0
                                if S==0:
                                    assert (c==1 and P+T==0) or (
                                        c==0 and all(x==y and x<=1 for x,y in zip(p,t)))
                            checks["three"] += 1
    _, edges, _, _ = complex_data()
    deg = Counter(i for e in edges for i in e)
    bound = sum(comb(2*k,2) for k in deg.values())
    assert bound == 618
    assert max(m*m-4*m+bound for m in range(len(edges)+1)) == 1575
    assert 1575+2*len(edges) == 1641
    print("第 7 节核对", checks["two"], "组基准值和", checks["three"],
          "组必要条件样本，另核算维数计数中的 618、1575、1641。")


def consequence_check():
    # 用 W_1=(2+ab)/4。先固定 13 个点的符号，逐面消去独立的面符号。
    faces, _, _, _ = complex_data()
    numerator = 0
    for signs in product((-1,1),repeat=13):
        numerator += prod(sum(prod(2+s*signs[x] for x in face) for s in (-1,1))
                          for face in faces)
    assert F(numerator,2**35*4**66) > F(1,2)**66
    # 只核对插值的方差和四圈计数，以下二点宿主图并非原文反例。
    atoms = list(product((-1,1),repeat=2))
    for k in range(11):
        s = F(k,10)
        W = {(i,j): (1-s)*(x!=y)+s*F(2+a*b,4)
             for i,(x,a) in enumerate(atoms) for j,(y,b) in enumerate(atoms)}
        p = sum(W.values())/16
        assert p == F(1,2)
        assert sum((w-p)**2 for w in W.values())/16 == (1-s)**2*p*(1-p)+s*s/16
        c4 = sum(W[i,j]*W[j,k]*W[k,l]*W[l,i] for i,j,k,l in product(range(4),repeat=4))/256
        assert c4 == sum((sum(W[i,z]*W[j,z] for z in range(4))/4)**2
                         for i,j in product(range(4),repeat=2))/16 > p**4
    for n in range(35,1001):
        assert 0 <= n**35-prod(range(n-34,n+1)) <= comb(35,2)*n**34
    print("第 8 节计算秩一扰动核在所给关联图上的密度，检查 11 个插值参数、966 个碰撞界。")


if __name__ == "__main__":
    signs()
    complex_check()
    kernel_check()
    transverse_check()
    orbit_check()
    planted_check()
    tail_check()
    consequence_check()


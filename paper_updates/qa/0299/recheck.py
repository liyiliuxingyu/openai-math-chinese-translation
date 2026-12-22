"""第 299 篇的有限复算。检验特定计算和实例，不验证一般定理。"""
from fractions import Fraction as F
from itertools import product


def hexagons():
    """第 1 节。用基 1, ω 表示三角格，满足 ω² = -ω - 1。"""
    def mul(p, q):
        a, b = p
        x, y = q
        return a*x - b*y, b*x + (a-b)*y

    def norm(p):
        a, b = p
        return a*a - a*b + b*b

    def color(p):
        a, b = p
        return (a + 2*b) % 7

    u = (2, -1)
    v = mul(u, (0, 1))
    assert v == (1, 3) and u[0]*v[1] - u[1]*v[0] == norm(u) == 7
    assert color(u) == color(v) == 0
    assert {color((i, 0)) for i in range(7)} == set(range(7))
    # N(a,b) ≡ (a+2b)(a+4b) (mod 7)，可逐一核查所有剩余类。
    for a, b in product(range(7), repeat=2):
        assert (norm((a,b)) - color((a,b))*(a+4*b)) % 7 == 0
    # 4N = (2a-b)^2 + 3b^2 = (2b-a)^2 + 3a^2。若 N≤7，两坐标绝对值均小于 4。
    same = [norm(p) for p in product(range(-3, 4), repeat=2)
            if p != (0, 0) and color(p) == 0]
    assert min(same) == 7
    r = F(2, 5)
    assert 2*r < 1 and 21*r*r > (1+2*r)**2
    print("七个陪集、49 组剩余类及同色六边形的距离界通过。")


def collisions():
    """第 2 节。用精确分数检查逼近、匹配及去掉对角线的常数。"""
    # 圆弧上界。两次一致逼近误差与非常数项误差，第一项和末项取严格界。
    assert F(1,16) + 2*F(1,64) + F(1,32) == F(1,8) < F(1,4)
    # 2γ²/τ² < 10^(-4)。坏纤维概率上界严格小于下列数。
    assert F(1,10000) / F(1,10) == F(1,1000) < F(1,100)
    mismatch = 2*(3*F(1,100))**2
    assert mismatch == F(18,10000) and 1-mismatch > F(95,100)
    # |J| > 10m²。乘以 m² 后，去对角线的损失小于 1/10。
    assert F(95,100)**2 - F(1,10) == F(321,400) > F(1,4)
    # 枚举三个相位乘积盒子的小规模分配，另有不匹配的指标。
    checks = 0
    for r in range(1, 5):
        size = r*r
        for bins in product(range(5), repeat=min(size, 3)):
            total = 10*size+1
            if sum(bins) > total:
                continue
            q = F(sum(bins), total)
            distinct = sum(v*(v-1) for v in bins)
            assert F(distinct, total**2) >= q*q/size - F(1,total)
            checks += 1
    print("碰撞估计中的常数与", checks, "组有限计数通过。")


def radial():
    """第 3 节。只验等模恒等式和有上限时的余数计算，不模拟遍历极限。"""
    directions = {(-1, 0)}
    for t in {F(a,b) for a in range(-5,6) for b in range(1,6)}:
        directions.add(((1-t*t)/(1+t*t), 2*t/(1+t*t)))
    identities = 0
    for a,b in product(range(1,8), repeat=2):
        A, B, L = a*a, b*b, a*b
        for x,y in directions:
            assert x*x + y*y == 1
            re, im = x*x - y*y, 2*x*y
            left = (A-B*re)**2 + (B*im)**2
            right = ((A-B)*x+L*(re-1))**2 + ((A-B)*y+L*im)**2
            assert left == (A-B)**2 + 4*A*B*y*y == right
            identities += 1
    updates = 0
    # 样本的代价函数在 0,...,p 上按差分不等式取闭包。余数逐步累加。
    for p in range(1, 22):
        for t in range(p+1):
            costs = [float('inf')]*(p+1)
            costs[p] = costs[t] = 1
            costs[0] = 0
            while True:
                old = costs[:]
                for a,b in product(range(p+1), repeat=2):
                    costs[abs(a-b)] = min(costs[abs(a-b)], old[a]+old[b])
                if costs == old:
                    break
            for a in range(p):
                if costs[a] == float('inf'):
                    continue
                for step in (0,p,-p,t,-t):
                    b = step % p
                    assert costs[b] <= 2
                    z = (a+b) % p
                    if a+b < p:
                        assert z == p-((p-a)-b)
                        assert costs[z] <= 2*costs[p]+costs[a]+costs[b]
                    elif a+b > p:
                        assert z == a-(p-b)
                        assert costs[z] <= costs[a]+costs[p]+costs[b]
                    else:
                        assert costs[z] == 0
                    assert costs[z] <= costs[a]+4
                    updates += 1
    print("等模恒等式", identities, "例及带符号余数更新", updates, "步通过。")


def circle_states():
    """第 5–6 节。分开核对畸变界的系数、角速度、弦长和有限支集列表。"""
    from itertools import combinations

    # 式 (5.11) 只用 C₀d ≤ 1/2 及有界几何和。取 c₀=1，C₀=2 的若干比值。
    for k in range(4, 30):
        d = F(1, k)
        growth = 1+d/2
        for n in (1, 2, 8, 32):
            partial = sum(growth**(-j) for j in range(1, n+1))
            assert 4*d*partial*(1+2*d) <= 8*(1+2*d) <= 12

    # γ 的弦长平方乘以 3 即所得正三角形的边长平方。
    assert 2 - 2*F(5,6) == F(1,3)
    # 直接解 Ja·θ' + Jb·φ' = −H 和转变速度的两种写法相对照。
    def dot(a, b):
        return a[0]*b[0]+a[1]*b[1]

    def J(a):
        return -a[1], a[0]

    def unit(t):
        return (1-t*t)/(1+t*t), 2*t/(1+t*t)
    directions = [unit(F(k, 3)) for k in range(-4,5)]
    count = 0
    for a,b,h in product(directions, repeat=3):
        det = dot(J(a),b)
        if not det:
            continue
        v = -dot(h,b)/det
        assert v == -dot(h,J(a))-dot(h,a)*dot(a,b)/det
        w = dot(h,a)/det
        assert all(J(a)[j]*v + J(b)[j]*w == -h[j] for j in (0,1))
        count += 1

    # 三圈、四圈及五圈的非空候选调色板。只列完全由圈上标号组成的情形。
    for n in (3,4,5):
        edges = [{i,(i+1)%n} for i in range(n)]
        allowed = [set(s) for k in (1,2) for s in combinations(range(n), k)
                   if not any(set(s) <= pair for pair in edges)]
        assert len(allowed) == {3:0,4:2,5:5}[n]
        assert all(len(s) == 2 and any(s == {i,(i+2)%n} for i in range(n)) for s in allowed)
    ds = [{i, (i+2)%5} for i in range(5)]
    for i, j in product(range(5), repeat=2):
        assert ds[i].isdisjoint(ds[j]) == ((i-j)%5 in (1,4))
    lists = 0
    for bits in range(1,32):
        ids = [j for j in range(5) if bits >> j & 1]
        common = set.intersection(*(ds[j] for j in ids))
        assert (not common) == any((j+1)%5 in ids for j in ids)
        lists += 1
    choices = [j for j in range(5) if not {(j-1)%5, (j+2)%5} & {2,4}]
    assert choices == [1,4]
    for j in choices:
        blocked = [{0,1}, {j,(j+1)%5}]
        i, = blocked[0] & blocked[1]
        assert all({i,(i+s)%5} in blocked for s in (-1,1))
    print("畸变系数、弦长、", count, "组角速度、", lists, "份五圈支集列表及 5 个剩余类通过。")


def crossings():
    """第 7 节。面积恒等式、圆盘合并的半径界和五顶点图内有限长的循环约化词。"""
    for k in range(2, 33):
        r = F(1, k)
        assert (1+r)**2 - (1-r)**2 == 4*r
        for j in range(2, 33):
            s = F(1, j)
            for t in range(11):
                d = (r+s)*F(t, 10)
                # 在同一直线上取圆心坐标 0，d。检验最小包围圆盘的半径。
                left, right = min(-r,d-s), max(r,d+s)
                u, radius = (left+right)/2, (right-left)/2
                assert abs(u)+r <= radius and abs(d-u)+s <= radius <= r+s

    def reduced(w):
        n = len(w)
        return all(len({w[i],w[i-1],w[i-2]}) == 3 for i in range(n))

    def edges(w):
        return {frozenset((w[i],w[i-1])) for i in range(len(w))}

    checked = 0
    for length in range(3, 8):
        # 用顶点置换把起点固定为 0。闭合边由最后一顶点指向 0。
        for rest in product(range(5), repeat=length-1):
            w = (0,)+rest
            if not reduced(w):
                continue
            path = w + (w[0],)
            a,b = min(((i,j) for j in range(1,len(path)) for i in range(j)
                       if path[i] == path[j]), key=lambda pair: pair[1]-pair[0])
            assert 3 <= b-a <= 5 and len(set(path[a:b])) == b-a
            for power in (w*2, w[::-1]*3):
                assert reduced(power) and edges(power) == edges(w)
            checked += 1
    print("31 个圆环的面积、10571 组圆盘合并、", checked, "个循环约化词的简单圈与幂通过。")


def angular():
    """第 8 节。穷举五圈的符号与步长，核对六位置词，检测四圈的相容性。"""
    def runs(signs, sign):
        return {i for i,v in enumerate(signs) if v == signs[i-1] == sign}

    legal = 0
    for signs in product((-1,1),repeat=5):
        a,b = runs(signs,1),runs(signs,-1)
        if not a or not b:
            continue
        assert sorted((len(a),len(b))) == [1,2] and not a & b
        choices = [{i,j} for i in a for j in b]
        x,y = [i for i in range(5) if {i,(i+2)%5} in choices]
        assert (x-y)%5 in (2,3)
        legal += 1
    assert legal == 10
    for step in product((-1,1),repeat=6):
        if all(sum(step[j:j+3])%5 in (0,2,3) for j in range(3)):
            # 还需最后一个以位置三起始的三步组。
            if sum(step[3:])%5 in (0,2,3):
                assert len(set(step)) == 1 and sum(step)%5 != 0

    diag = [{0,2},{1,3}]
    splits = [w for w in product((-1,1),repeat=4) if runs(w,1) and runs(w,-1)]
    assert len(splits) == 4
    for w in splits:
        opposite = tuple(-x for x in w)
        assert runs(w,1) | runs(w,-1) in diag
        assert runs(w,1) == runs(opposite,-1)
    words = [w for w in product("XUV",repeat=6)
             if all(w[i] != w[i-1] and (w[i] == w[i-3] or "X" in (w[i],w[i-3]))
                    for i in range(6))]
    def compatible(u,v):
        return all(u[i]=="X" or u[i] not in (v[i-1],v[(i+1)%6]) for i in range(6))

    isolated = 0
    for w in words:
        assert "X" in w
        parity = {i%2 for i,c in enumerate(w) if c=="X"}
        if len(parity) == 2:
            assert w[:3] == w[3:] and set(w[:3]) == set("XUV")
            assert [v for v in words if compatible(w,v)] == [w]
            isolated += 1
        else:
            p, = parity
            for v in words:
                if compatible(w,v) and {i%2 for i,c in enumerate(v) if c=="X"} == {1-p}:
                    d,e = set(w[1-p::2]),set(v[p::2])
                    assert len(d) == len(e) == 1 and d | e == {"U","V"}
    assert isolated == 6
    print("五圈 32 种符号、64 种步长，四圈 4 种分割、", len(words), "个六位置词及相容性通过。")


def moser():
    """精确核算第 8 节的 7 点坐标、单位边、残差、区间及三染色障碍。"""
    import re
    from itertools import combinations
    from pathlib import Path

    source = Path(__file__).resolve().parents[2] / "translated/0299/sections/angular.tex"
    tex = source.read_text(encoding="utf-8")
    tables = re.findall(r"\\midrule\s*(.*?)\s*\\bottomrule",tex,re.S)
    assert len(tables) == 2
    names = ["0","A","B","T","uA","uB","uT"]
    def rows(block):
        table = {}
        for line in block.strip().splitlines():
            k,*data = re.findall(r"\\\((.*?)\\\)", line)
            assert len(data)==4 and k not in table
            table[k] = tuple(map(F,data))
        assert list(table) == names
        return table
    bounds, factors = map(rows,tables)
    residuals = re.findall(r"(?m)^\s*(0|u?[ABT])&(-?\d+)&(-?\d+)",tex)
    assert [p[0] for p in residuals] == names
    wide = re.findall(r"\((\d+\.\d+),(\d+\.\d+)\)",tex.rsplit("2.495/4",1)[1])
    assert len(wide) == 7

    # 用有理数向量表示基 1、√3、√11、√33 下的元素。
    def lin(a=0,b=0,c=0,d=0):
        return tuple(map(F,(a,b,c,d)))

    def add(x,y):
        return tuple(a+b for a,b in zip(x,y))

    def scale(x,r):
        return tuple(a*r for a in x)

    def sub(x,y):
        return add(x,scale(y,-1))

    def mul(x,y):
        z = [F(0)]*4
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                z[i^j] += a*b*(1,3,11,33)[i&j]
        return tuple(z)

    def cmul(p,q):
        a,b = p
        c,d = q
        return sub(mul(a,c),mul(b,d)),add(mul(a,d),mul(b,c))

    def distance(p,q):
        x,y = (sub(a,b) for a,b in zip(p,q))
        return add(mul(x,x),mul(y,y))

    r = F(1,2)
    points = {"0":(lin(),lin()),"A":(lin(0,r),lin(r)),
              "B":(lin(0,r),lin(-r)),"T":(lin(0,1),lin())}
    u = lin(F(5,6)),lin(0,0,F(1,6))
    points.update({"u"+k:cmul(u,points[k]) for k in ("A","B","T")})
    for k,sign in (("uA",1),("uB",-1)):
        assert points[k] == (lin(0,F(5,12),F(-sign,12)),lin(F(5*sign,12),0,0,F(1,12)))
    assert points["uT"] == (lin(0,F(5,6)),lin(0,0,0,F(1,6)))
    rotation = lin(F(35,37)),lin(F(12,37))
    shift = lin(F(-290,250)),lin(F(149,250))
    placed = {k:cmul(rotation,tuple(map(add,p,shift))) for k,p in points.items()}
    edges = set()
    for i,j in combinations(range(7),2):
        a,b = names[i],names[j]
        d = distance(points[a],points[b])
        assert d == distance(placed[a],placed[b]) and d != lin()
        if d == lin(1):
            edges.add((i,j))
    assert edges == {(0,1),(0,2),(1,2),(1,3),(2,3),
                     (0,4),(0,5),(4,5),(4,6),(5,6),(3,6)}
    for colors in product(range(3),repeat=7):
        assert any(colors[i] == colors[j] for i,j in edges)

    # 用根式区间中点计算有理近似值，并逐项控制系数与坐标的误差。
    A,B,eps,h = map(F,("1.732055","3.316625","0.000005","0.00011"))
    assert (A-eps)**2 < 3 < (A+eps)**2
    assert (B-eps)**2 < 11 < (B+eps)**2
    delta = (A+B)*eps+eps**2
    assert delta == F("0.000025243425") < F("0.000026") < 6*eps
    unit = (1,A,B,A*B)
    error = (0,eps,eps,delta)
    den = 710400000000
    assert den//20000 == 35520000 and F(47,37)*eps+F("0.00005") < h
    for (k,dx,dy), radius in zip(residuals,wide):
        x,y,p_upper,p_lower = bounds[k]
        by,bh,a,b = factors[k]
        for g,z,c,num in zip(points[k],placed[k],(x,y),(dx,dy)):
            assert sum(abs(t)*v for t,v in zip(g,error)) <= eps
            assert sum(abs(t)*v for t,v in zip(z,error)) <= F(47,37)*eps
            assert sum(t*v for t,v in zip(z,unit)) - c == F(int(num),den)
            assert abs(int(num)) < 35520000 and abs(c) > h
        m,n = (abs(c)*10**5 for c in (x,y))
        assert m.denominator == n.denominator == 1
        xl,xu,yl,yu = [F((int(c)+e)**2,10**10) for c in (m,n) for e in (-11,11)]
        assert [xl,xu,yl,yu] == [(abs(c)+e)**2 for c in (x,y) for e in (-h,h)]
        ll,lu = xl+yl,xu+yu
        H = max(abs(3*xl-yu),abs(3*xu-yl))
        assert yu < by and H < bh and 0 < a < ll <= lu < b < 4
        assert b < 1 or 1 < a
        assert F(radius[0]) <= a and b <= F(radius[1])
        def lower(l,r):
            return l**3*(1-r/4)*min(abs(l-1),abs(r-1))**2
        assert yu*H**2 < by*bh**2 < p_upper < p_lower < lower(a,b) < lower(ll,lu)
    print("七点证书通过。21 对距离、11 条单位边、2187 个三标号赋值、14 个残差和两表的全部区间界。")


if __name__ == "__main__":
    hexagons()
    collisions()
    radial()
    circle_states()
    crossings()
    angular()
    moser()


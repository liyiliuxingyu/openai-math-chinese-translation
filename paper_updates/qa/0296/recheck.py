"""第 296 篇的有限实例复算。仅用 Python 标准库，不验证渐近构造或一般证明。"""
from itertools import combinations, permutations, product
from collections import Counter


def holes():
    """按式 (2.1) 在 F₂² 上枚举对称型和线性泛函，不预设缺边的对称性。"""
    def dot(x, y):
        return (x & y).bit_count() % 2
    for dim in (2, 3):
        ambient = range(2**dim)
        # 二元域上两个互异非零列恰好线性无关。第三个非零向量为列之和。
        maps = [(0, p, q, p ^ q) for p, q in permutations(ambient[1:], 2)]
        frames = list(product(maps, ambient))
        pull = {(u, U): dot(u, U[1]) + 2*dot(u, U[2]) for U, u in frames}
        total = 0
        for a, aa, ab, bb in product(range(4), range(2), range(2), range(2)):
            col1, col2 = aa + 2*ab, ab + 2*bb
            r = [a ^ t for t in (0, col1, col2, col1 ^ col2)]
            pairs = [(x, y) for x, y in product(range(4), repeat=2)
                     if dot(a, x) != dot(a, y)]
            neighbors = []
            for U, u in frames:
                row = set()
                for j, (V, v) in enumerate(frames):
                    left, right = pull[v, U], pull[u, V]
                    if any(U[x] == V[y] and left == r[x] and right == r[y] for x, y in pairs):
                        row.add(j)
                neighbors.append(row)
            for i, row in enumerate(neighbors):
                assert i not in row
                for j in row:
                    assert i in neighbors[j] and row.isdisjoint(neighbors[j])
                total += len(row)
        assert total > 0
        print("缺边关系", dim, "维环境，顶点类型", len(frames),
              "参数组", 32, "有序对检查", 32*len(frames)**2, "有向缺边总数", total)


def cuts():
    """将测度放大 36 倍，逐一求残量网络中可达的顶点，再穷举割核对。"""
    w = (1, 2, 3)
    m, W = 2, sum(w)
    pairs = list(product(range(3), repeat=2))
    for B in (2, 4, 8):
        count = 0
        for mask in range(512):
            R = [(i, j) for h, (i, j) in enumerate(pairs) if mask >> h & 1]
            C = [[0]*8 for _ in range(8)]
            for i in range(3):
                C[0][1+i] = C[4+i][7] = m*w[i]*W
            for i, j in R:
                C[1+i][4+j] = B*w[i]*w[j]
            residual = [row[:] for row in C]
            flow = 0
            while True:
                parent = {0: None}
                queue = [0]
                for x in queue:
                    for y, cap in enumerate(residual[x]):
                        if cap and y not in parent:
                            parent[y] = x
                            queue.append(y)
                if 7 not in parent:
                    break
                path, x = [], 7
                while x:
                    path.append((parent[x], x))
                    x = parent[x]
                delta = min(residual[x][y] for x, y in path)
                flow += delta
                for x, y in path:
                    residual[x][y] -= delta
                    residual[y][x] += delta
            assert flow == min(
                sum(C[x][y] for x in range(7) if x in Z for y in range(1, 8) if y not in Z)
                for Z in ({0} | {z for z in range(1, 7) if bits >> (z-1) & 1}
                          for bits in range(64)))
            if flow >= W**2:
                continue
            count += 1
            L0 = {i for i in range(3) if i+1 not in parent}
            R0 = {i for i in range(3) if i+4 in parent}
            S = L0 | R0
            E0 = {(i, j) for i, j in R if i not in L0 and j not in R0}
            assert m*sum(w[i] for i in S) < W
            assert B*sum(w[i]*w[j] for i, j in E0) < W**2
            assert all(i in S or j in S or (i, j) in E0 for i, j in R)
        print("终止割", B, "全部关系", 512, "无可行分布", count)


def graph_bounds():
    """穷举至六阶。用删点、缩边逐阶求 h，另行枚举两两接触的匹配。"""
    order = []
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        bit = {e: 1 << i for i, e in enumerate(edges)}
        def cross(e, f):
            return sum(bit[tuple(sorted((x, y)))] for x in e for y in f)
        matchings = []
        for k in range(n//2, 0, -1):
            for matching in combinations(edges, k):
                if len(set().union(*matching)) == 2*k:
                    matchings.append((k, sum(bit[e] for e in matching),
                                      [cross(e, f) for e, f in combinations(matching, 2)]))
        def minor(v, u=None):
            # 删除 v；若给定 u，先将 v 合并到 u。
            m = {}
            for i, (x, y) in enumerate(edges):
                a, b = (u if z == v else z - (z > v) for z in (x, y))
                if a is None or b is None or a == b:
                    continue
                m[i] = oldbit[tuple(sorted((a, b)))]
            return list(m.items())
        if n > 1:
            smaller = order
            moves = [(0, minor(v)) for v in range(n)]
            moves += [(bit[u, v], minor(v, u)) for u, v in edges]
        order = []
        counts = Counter()
        for G in range(1 << len(edges)):
            if G == (1 << len(edges))-1:
                h = n
            else:
                h = 1
                for need, move in moves:
                    if need and not G & need:
                        continue
                    H = 0
                    for j, target in move:
                        if G >> j & 1:
                            H |= target
                    h = max(h, smaller[H])
            order.append(h)
            c = next((size for size, required, contacts in matchings
                      if G & required == required and all(x & G for x in contacts)), 0)
            assert 3*h <= n + 4*c + 2
            counts[h] += 1
        assert len(order) == 2**(n*(n-1)//2) and counts[1] == counts[n] == 1
        print("图阶", n, "带标号简单图", len(order), "按哈德维格数", sorted(counts.items()))
        oldbit = bit


def list_sums():
    """复核引理 6.2 的对称矩阵补全步骤。对两非空列表之并重新编号。"""
    from functools import reduce
    from operator import xor

    matrices = requests = accepted = 0
    for n in range(2, 6):
        V = range(2**n)
        for k in range(1, n):
            a, b = 2**k - 1, 2**n - 2**k
            possible = set()
            # 全部对称矩阵的对角线与两组行和。
            for diag in V:
                for mask in range(2**(n*(n-1)//2)):
                    rows = [diag & (1 << i) for i in range(n)]
                    for bit, (i, j) in enumerate(combinations(range(n), 2)):
                        if mask >> bit & 1:
                            rows[i] |= 1 << j
                            rows[j] |= 1 << i
                    possible.add((diag, reduce(xor, rows[:k]), reduce(xor, rows[k:])))
                    matrices += 1
            # 独立枚举三元组，仅按两个自配对条件和一个相互配对条件筛选。
            prescribed = set()
            for d, x, y in product(V, repeat=3):
                requests += 1
                if ((d ^ x) & a).bit_count() % 2 or ((d ^ y) & b).bit_count() % 2:
                    continue
                if (x & b).bit_count() % 2 == (y & a).bit_count() % 2:
                    prescribed.add((d, x, y))
            assert possible == prescribed and len(possible) == 2**(3*n-3)
            accepted += len(possible)
    assert (matrices, requests, accepted) == (134280, 144448, 18056)
    print("列表长度配置", 10, "对称矩阵实例", matrices, "指定值三元组", requests, "可实现", accepted)


def quadratic_bias():
    """逐一检验四维二元空间中次数至多为二的布尔多项式及其仿射限制。"""
    points = range(16)
    zero = frozenset([0])
    spaces, todo = {zero}, [zero]
    while todo:
        U = todo.pop()
        for a in set(points) - U:
            W = U.union(a ^ x for x in U)
            if W not in spaces:
                spaces.add(W)
                todo.append(W)
    # 每个线性子空间按平移取遍互异的仿射陪集，包括点和全空间。
    flats = {U: {frozenset(a ^ x for x in U) for a in points} for U in spaces}
    assert len(flats) == 67 and sum(map(len, flats.values())) == 307
    pairs = list(combinations(range(4), 2))
    tested = 0
    for coefficients in range(1 << len(pairs)):
        q = [sum(((coefficients >> k) & (x >> i) & (x >> j) & 1)
                 for k, (i, j) in enumerate(pairs)) % 2 for x in points]
        # 直接数极化型的根空间元素，不从符号和反推秩。
        def polar_rank(U):
            size = sum(all(q[x ^ y] == (q[x] ^ q[y]) for y in U) for x in U)
            assert size > 0 and size & (size-1) == 0
            return len(U).bit_length() - size.bit_length()
        rank = polar_rank(points)
        assert rank % 2 == 0
        bounds = []
        for U, cosets in flats.items():
            c = 5 - len(U).bit_length()
            r = polar_rank(U)
            assert r % 2 == 0 and r >= rank - 2*c
            bounds.extend((A, len(U) >> (r//2)) for A in cosets)
        for affine in range(32):
            signs = [1 - 2*(q[x] ^ (((x | 16) & affine).bit_count() & 1)) for x in points]
            if coefficients or affine:
                degree = 2 if coefficients else int(bool(affine & 15))
                assert signs.count(-1) >= 16 >> degree
            for A, bound in bounds:
                assert abs(sum(signs[x] for x in A)) <= bound
                tested += 1
    assert tested == 2048 * 307
    print("四维布尔多项式", 2048, "仿射子空间", 307, "符号和检查", tested)


def status_checks():
    """第 13 节中类方程及短字的有限代数检查，不模拟概率极限。"""
    # 三维二元空间中的有序类对和所有权向量，含零类、零权。
    for e in product(range(8), repeat=2):
        support = tuple(int(bool(x)) for x in e)
        solutions = set()
        for s1, s2, r1, r2 in product(range(2), repeat=4):
            s, r = (s1, s2), (r1, r2)
            if all(s[j]*e[i] == r[i]*e[j] for i, j in product(range(2), repeat=2)):
                solutions.add((s, r))
        if e == (0, 0):
            assert len(solutions) == 16
        else:
            expected = {((0, 0), (0, 0))}
            if len(set(e) - {0}) == 1:
                expected.add((support, support))
            assert solutions == expected
    # 取两个有效空间的维数均为零。基础空间对应 (q,h_A,h_B)，另两位对应 p_A,p_B。
    # 每个基础向量取一个提升，假定在任意新标号处均可取得相同的提升。
    # 如此可逐一枚举全部提升函数。基础向量为零时，提升也保留为非空列表中的项。
    B = range(8)
    triples = [(a, b, c) for a, b, c in combinations(B, 3) if a ^ b ^ c == 0]
    ranks = Counter()
    for ps in product(range(4), repeat=8):
        lifts = [(i << 2) | p for i, p in enumerate(ps)]
        span = {0}
        for v in lifts:
            span |= {u ^ v for u in span}
        kernel = {x for x in span if x < 4}
        # 重复字母在二元域中成对消去。用至多两个长度不超过三的字作校正。
        short = {0, lifts[0]} | {lifts[a] ^ lifts[b] ^ lifts[c] for a, b, c in triples}
        corrections = {u ^ v for u in short for v in short}
        assert corrections == kernel
        assert span == {x ^ u for x in lifts for u in corrections}
        ranks[len(kernel).bit_length()-1] += 1
    assert ranks == {0: 64, 1: 5952, 2: 59520}
    print("类方程实例", 8**2 * 16, "提升函数", sum(ranks.values()), "核维数分布", sorted(ranks.items()))


def scales():
    """用有理数复核附录 A 的部分系数与余量。不展开天文数量级的幂。"""
    from fractions import Fraction as F
    from math import ceil
    C0, g = 1000, 10**9 + 1
    D, kmax = 4*C0*g, 56*(g-1)
    zeta = F(1, 1000*kmax)
    K1 = ceil(4*(D+1)/zeta)
    r, L0 = 2*K1+2, 100*(D+10)
    d0 = 4*r*L0
    u0 = 10*(K1+d0+1)
    K = ceil(10*(D+K1+u0+10)/zeta)
    R = 2*(K+20)
    assert g % 2 and D == 4000*g
    assert 4*K1+2*d0 < u0 and 2*(K+14) <= R
    assert F(48, 100)*L0 - D > 0
    assert 28*2*(g-1) == kmax and 2*zeta*kmax == F(2, 1000)
    # (A.13) 两边移项后除以 g-1，再比较 r₀ 的系数。
    assert F(g-4*D//g, 2)-2*1000 == F(g-20000, 2) > 0
    # 对数点质量界在 t=1、k=kmax 处的松弛量及斜率。
    slack = (1-2*zeta)-F(95, 100)
    assert slack > 0 and slack-F(1, 100)-2*zeta*kmax > 0
    assert F(1, 2)-F(95, 100) == -F(45, 100)
    gap = 100*g-kmax-F(3, 100)
    assert gap == 44*g+F(5597, 100) > 0
    assert 2*C0*g-D == -2000*g
    print("附录 A", "k_max", kmax, "碰撞指数余量", gap)


if __name__ == "__main__":
    holes()
    cuts()
    graph_bounds()

    list_sums()
    quadratic_bias()
    status_checks()
    scales()

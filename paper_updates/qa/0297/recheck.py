"""第 297 篇的独立有限检查。这里只检验列出的具体实例，不验证一般证明。"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import acosh, cosh, dist, isclose, log, sinh
from collections import Counter


def chromatic():
    """定理 1.1 所用独立数界及第 3 节末的精确色数公式。两侧用不同递推计算。"""
    counts = Counter()
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            neighbors = [0] * n
            for j, (x, y) in enumerate(edges):
                if (mask >> j) & 1:
                    neighbors[x] |= 1 << y
                    neighbors[y] |= 1 << x
            if any(not ((neighbors[i] >> j) & 1 or (neighbors[i] >> k) & 1 or (neighbors[j] >> k) & 1)
                   for i, j, k in combinations(range(n), 3)):
                continue

            @lru_cache(None)
            def colors(vertices):
                if not vertices:
                    return 0
                x = vertices & -vertices
                rest = vertices ^ x
                best = n
                subset = rest
                while True:
                    block = x | subset
                    if not any((block >> i) & 1 and neighbors[i] & block for i in range(n)):
                        best = min(best, 1 + colors(vertices ^ block))
                    if not subset:
                        return best
                    subset = (subset - 1) & rest

            @lru_cache(None)
            def matching(vertices):
                if not vertices:
                    return 0
                i = vertices.bit_length() - 1
                rest = vertices ^ (1 << i)
                candidates = rest & ~neighbors[i]
                best = matching(rest)
                while candidates:
                    j = candidates & -candidates
                    best = max(best, 1 + matching(rest ^ j))
                    candidates ^= j
                return best

            full = (1 << n) - 1
            assert colors(full) == n - matching(full) >= (n + 1) // 2
            counts[n] += 1
    assert counts == {1: 1, 2: 2, 3: 7, 4: 41, 5: 388, 6: 5789}, counts
    print("独立数至多二的带标号图，色数与补图匹配数", sorted(counts.items()))


def tree_points():
    """式 (2.9)、(2.10)。各段包含全部顶点及每条边的中点，也包括退化段。"""
    pairs = points = 0
    for parents in [(), (0,), (0, 1, 2, 3, 4), (0, 0, 0, 0, 0), (0, 0, 1, 1, 2), (0, 1, 1, 2, 3)]:
        n = len(parents) + 1
        size = 2 * n - 1
        idx = range(size)
        d = [[(0 if i == j else size) for i in idx] for j in idx]
        for j, i in enumerate(parents):
            middle = n + j
            for x in [i, j + 1]:
                d[x][middle] = d[middle][x] = 1
        for k, i, j in product(idx, repeat=3):
            d[i][j] = min(d[i][j], d[i][k] + d[k][j])
        triples = [(a, b, p) for a, b in product(range(n), repeat=2)
                   for p in idx if d[a][p] + d[p][b] == d[a][b]]
        for a, b, p in triples:
            for x in idx:
                assert d[x][p] == max(d[a][x] - d[a][p], d[b][x] - d[b][p])
                points += 1
            for c, e, q in triples:
                assert d[p][q] == max(d[u][w] - d[u][p] - d[w][q] for u in (a, b) for w in (c, e))
                pairs += 1
    print("树上线段点恒等式，配对和单点", pairs, points)


def hyperbolic():
    """式 (2.4)–(2.8)。一组含重合标记点、重合方向和不同半径的双曲构型。"""
    rays = [(1, 0), (0, 1), (-1, 0), (3/5, 4/5), (4/5, 3/5)]
    data = [(0, rays[0]), (0, rays[1])] + list(product([0.25, 1.5, 3.0], rays))
    idx = range(len(data))
    r = [t for t, _ in data]
    z = [(cosh(t), x * sinh(t), y * sinh(t)) for t, (x, y) in data]

    def length(x, y):
        return acosh(max(1.0, x[0]*y[0] - x[1]*y[1] - x[2]*y[2]))

    h = [[0.] * len(data) for _ in data]
    raw_max = 0.
    for i, j in product(idx, repeat=2):
        q = dist(data[i][1], data[j][1]) / 2
        h[i][j] = min(r[i], r[j], -log(q) if q else float('inf'))
        d = length(z[i], z[j])
        rhs = cosh(r[i] - r[j]) + 2*sinh(r[i])*sinh(r[j])*q*q
        assert isclose(cosh(d), rhs, rel_tol=2e-12)
        raw_max = max(raw_max, abs(d - r[i] - r[j] + 2*h[i][j]))
    assert raw_max <= 4
    a = [row[:] for row in h]
    for m, i, j in product(idx, repeat=3):
        a[i][j] = max(a[i][j], min(a[i][m], a[m][j]))
    dt = [[r[i]+r[j]-2*a[i][j] for j in idx] for i in idx]
    for i, j in product(idx, repeat=2):
        assert h[i][j] <= a[i][j] <= h[i][j] + log(len(data)-1)
        assert a[i][j] <= min(r[i], r[j])
        assert abs(dt[i][j] - length(z[i], z[j])) <= 4 + 2*log(len(data)-1)
    for i, j, m in product(idx, repeat=3):
        assert a[i][j] >= min(a[i][m], a[m][j])
    segments = []
    for i, j in product(idx, repeat=2):
        d = length(z[i], z[j])
        for theta in (0, 0.5, 1):
            t = theta*d
            x = z[i] if d == 0 else tuple((sinh(d-t)*u+sinh(t)*v)/sinh(d) for u, v in zip(z[i], z[j]))
            assert abs(length(z[i], x) - t) < 2e-6
            segments.append(([(i, theta*dt[i][j]), (j, (1-theta)*dt[i][j])], x))
    err = max(abs(length(x, y) - max(dt[i][j]-t-u for i, t in p for j, u in q))
              for p, x in segments for q, y in segments)
    assert err <= 11*(4+2*log(len(data)+1))
    print("双曲线段比较，点对数与最大距离误差", len(segments)**2, round(err, 8))


def inverse_roots():
    """正定配对块及其正定逆平方根。用有理数精确检验第二次归一化。"""
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    def multiply(a, b):
        return [[dot(row, col) for col in zip(*b)] for row in a]

    def product_pair(a, b):
        return [[a, b], [b, a]]

    units = product_pair(1, 0)
    count = 0
    for p, q in combinations(range(1, 20), 2):
        u, v = F(q*q-p*p-2*p*q, q*q+p*p), F(q*q-p*p+2*p*q, q*q+p*p)
        if not 0 < u < 1 < v:
            continue
        c = 1-u*u
        assert v*v == 1+c
        d = product_pair(1, -c)
        b = product_pair((1/u+1/v)/2, (1/u-1/v)/2)
        assert all(x > 0 for row in b for x in row)
        assert multiply(multiply(b, d), b) == units
        # 省去 R、H 共同的 1/sqrt(2) 因子，不影响正交性和大小比较。
        r, h = [1, -1], [1, 1]
        assert dot(r, multiply(d, b)[0]) == v
        assert dot(r, [dot(row, h) for row in multiply(d, b)]) == 0
        for x, y in product(range(-4, 1), repeat=2):
            assert abs(dot(r, [x, y])) <= -dot(h, [x, y])
        count += 1
    assert count > 0
    print("有理数正定块、精确正交补和异组符号估计", count)


def constants():
    """第 3 节的常数。从阈值处用有理数检验最后的秩增益。"""
    for j in range(1, 101):
        a = F(1, j)
        k = 5*j * ((5*j - 1).bit_length() + 1)
        c = F(1, 40*k)
        tau = c/2340
        delta = tau**4/3
        assert tau <= F(1, 8) and delta <= min(F(1, 3*8**4), c/12)
        assert F(2, 5) - delta/2 - F(5, 2)*tau**2 > F(3, 10)
        assert delta/2 + F(5, 2)*tau**2 + delta <= 3*tau**2
        assert 3 + F(128, 49) == F(275, 49)
        assert c/9 - 64*tau - F(275, 49)*tau**2 >= c/9-65*tau >= c/12 > 0
    print("矩阵障碍的 100 组有理参数")


def frame_orbits():
    """第 5.1 节。枚举固定格拉姆矩阵的单射标架及同时线性作用。"""
    def scalar(x, y):
        return (x & y).bit_count() % 2

    def images(columns):
        vals = [0]
        for col in columns:
            vals += [x ^ col for x in vals]
        return vals

    checked = orbits = 0
    for n in [1, 2, 3]:
        frames = {p: [u for u in product(range(1, 1 << n), repeat=p)
                      if len(set(images(u))) == 1 << p] for p in range(1, n + 1)}
        actions = []
        for cols in frames[n]:
            # 先确定对偶基，再以点积守恒检验整张作用表。
            dual = [next(x for x in range(1 << n) if all(scalar(x, cols[i]) == (i == j)
                        for i in range(n))) for j in range(n)]
            left, right = images(cols), images(dual)
            assert all(scalar(left[i], right[j]) == scalar(i, j)
                       for i, j in product(range(1 << n), repeat=2))
            actions.append((left, right))
        for p, q in product(frames, repeat=2):
            groups = {}
            for a, b in product(frames[p], frames[q]):
                gram = tuple(scalar(x, y) for x in a for y in b)
                groups.setdefault(gram, set()).add((a, b))
            for group in groups.values():
                a, b = next(iter(group))
                orbit = {(tuple(l[x] for x in a), tuple(r[y] for y in b)) for l, r in actions}
                assert orbit == group
                orbits += 1
            upper = F(1, 1 << (p*q))
            lower = upper * (1-F(1 << p, 1 << n)) * (1-F(1 << (p+q), 1 << n))
            for g in product(range(2), repeat=p*q):
                probability = F(len(groups.get(g, ())), 1 << (n*(p+q)))
                assert lower <= probability <= upper
                checked += 1
    print("单射标架轨道、逐个格拉姆矩阵概率", orbits, checked)


def sparse_channels():
    """第 5.2 节的留存率与平移事件，只检验单个分量的一侧。"""
    count = 0
    for n in [2, 3]:
        universe = range(1 << n)
        for x, y in combinations(universe[1:], 2):
            nonzero = {x, y, x ^ y}
            usable = [{i for i in universe if mask >> i & 1} for mask in range(1 << len(universe))]
            survived = [s for s in usable if nonzero <= s]
            # h = 2，p = 1/2，非零像有三个。零也是一个独立的隶属比特。
            assert 8 * len(survived) == len(usable)
            for v in universe[1:]:
                shifted = {a ^ v for a in nonzero}
                extra = shifted - nonzero
                hits = sum(bool(s & shifted) for s in survived)
                assert ((0 in extra) == (v in nonzero))
                prob = F(hits, len(survived))
                assert prob == (1 if shifted & nonzero else 1 - F(1, 1 << len(extra)))
                count += 1
    print("通道像留存与非零平移", count)


def boolean_moments():
    """第 6.1 节。小维数布尔点矩的秩与选择器标号。"""
    def rank(rows):
        pivots = {}
        for v in rows:
            while v:
                bit = v.bit_length()
                if bit not in pivots:
                    pivots[bit] = v
                    break
                v ^= pivots[bit]
        return len(pivots)

    def xor_all(values):
        x = 0
        for y in values:
            x ^= y
        return x

    def evaluate(s, degree, bits):
        return sum(1 << p for p in range(1 << bits)
                   if p.bit_count() <= degree and (s & p) == p)

    def point(z, dim):
        return tuple(z if z >> i & 1 else 0 for i in range(dim))

    def span(basis):
        rows = [tuple(0 for _ in basis[0])]
        for v in basis:
            rows += [tuple(a ^ b for a, b in zip(x, v)) for x in rows]
        return rows

    for d in range(1, 5):
        all_rows = {tuple(r) for r in span([point(2*z+1, d+1) for z in range(1 << d)])}
        assert len(all_rows) == 1 << (1 + d*(d+1)//2)
        assert all((r[i] >> i & 1) == (r[0] >> i & 1) for r in all_rows for i in range(d+1))
    independent = 0
    for k in range(1, 5):
        for choice in combinations(range(8), k):
            assert rank([evaluate(s, k-1, 3) for s in choice]) == k
            independent += 1
    base = [2*z+1 for z in range(4)]
    original = span([point(z, 3) for z in base])
    assert len(set(original)) == 16
    arrays = []
    for s in range(4):
        vector = evaluate(s, 2, 2)
        block = span([point(sum(z << (3*i) for i in range(4) if vector >> i & 1), 12)
                      for z in base])
        arrays.append(list(zip(block, map(rank, original))))
    count = 0
    for items in product(*arrays):
        blocks, ranks = zip(*items)
        r = rank([xor_all(row) for row in zip(*blocks)])
        assert sum(x != 0 for x in ranks) <= r == sum(ranks)
        count += 1
    print("选择器插值、布尔点矩分解的秩", independent, count)


def gradient_checks():
    """第 7 节的商空间与对称矩阵兼容条件。各坐标按二元域计算。"""
    trials = solutions = 0
    for d in range(1, 5):
        pairs = list(combinations(range(d+1), 2))
        # 把非对角元和左上角全部枚举，对角元按仿射点矩恒等式填入。
        for bits in product((0, 1), repeat=1+len(pairs)):
            m = [[0]*(d+1) for _ in range(d+1)]
            m[0][0] = bits[0]
            for (i, j), b in zip(pairs, bits[1:]):
                m[i][j] = m[j][i] = b
            for j in range(1, d+1):
                m[j][j] = m[0][j]
            for y in product((0, 1), repeat=d):
                v = (1,) + y
                trials += 1
                # 商映射 x -> x[1:] + x[0] y 同时作用于两个因子。
                killed = all((m[i][j] ^ v[i]*m[0][j] ^ v[j]*m[i][0] ^
                              v[i]*v[j]*m[0][0]) == 0
                             for i, j in product(range(1, d+1), repeat=2))
                if killed:
                    solutions += 1
                    assert all(m[i][j] == m[0][0]*v[i]*v[j]
                               for i, j in product(range(d+1), repeat=2))
    assert solutions == 2 * sum(1 << d for d in range(1, 5))
    compatible = 0
    for n in range(2, 6):
        # 先减去给定的对角矩阵。用两个连续的非空列表分割坐标。
        # 置换坐标不影响该问题。
        for split in range(1, n):
            a = (1 << split) - 1
            b = ((1 << n)-1) ^ a
            realized = set()
            for bits in product((0, 1), repeat=n*(n-1)//2):
                rows = [0]*n
                for u, (i, j) in zip(bits, combinations(range(n), 2)):
                    rows[i] |= u << j
                    rows[j] |= u << i
                realized.add(tuple(sum(((r & v).bit_count() % 2) << k
                                       for k, r in enumerate(rows)) for v in (a, b)))
            allowed = {(p, q) for p, q in product(range(1 << n), repeat=2)
                       if (a & p).bit_count() % 2 == (b & q).bit_count() % 2 == 0
                       and (a & q).bit_count() % 2 == (b & p).bit_count() % 2}
            assert allowed == realized
            compatible += len(allowed)
    print("两侧商映射检验、被消去的矩阵与向量对、相容的行和", trials, solutions, compatible)


def filtered_collisions():
    """第 8 节。用非均匀次概率测度核对碰撞、重叠和逐对剪枝。"""
    trials = 0
    params = ((F(1, 2), F(1, 2)), (F(1, 3), F(2, 3)), (F(1), F(0)))
    for m in (2, 3, 4):
        den = 24
        weights = (2, 1, 5, 3, 2, 6, 4, 1)
        for left, right in product(params, repeat=2):
            for threshold in (1, 3, 5, 7):
                collision = pruned = F(0)
                masses = [[F(0)]*m for _ in range(2)]
                for a, b in product(range(2), repeat=2):
                    cells = [Counter(), Counter()]
                    for side, (x, y) in enumerate(((a, b), (b, a))):
                        for i, weight in enumerate(weights):
                            # 接受和键只用本侧参数。记录划分可用对侧的参数。
                            if (i + x + 2*side) % 5 == 0:
                                continue
                            key = (i + x + side) % m
                            cells[side][key, (i + y*(i//2)) % 3] += weight
                            masses[side][key] += left[a]*right[b]*F(weight, den)
                    def mass(pos, key, t):
                        return F(sum(c for (k, r), c in cells[pos].items() if k == key and c >= t), den)
                    pre, post = (sum(mass(0, k, t)*mass(1, k, t) for k in range(m))
                                 for t in (0, threshold))
                    assert 0 <= pre-post <= 2*3*F(threshold, den)
                    collision += left[a]*right[b]*pre
                    pruned += left[a]*right[b]*post
                overlap = sum((m*x)*(m*y)*F(1, m) for x, y in zip(*masses))
                assert overlap == m*collision
                assert 0 <= overlap - m*pruned <= 2*m*3*F(threshold, den)
                trials += 1
    print("次概率测度的重叠与剪枝", trials)


def four_phases():
    """第 9 节。单对通道的特征标均值和四相位比特的反演。"""
    count = 0
    for n in range(1, 4):
        vectors = range(1 << n)
        for rows in product(vectors, repeat=n):
            actions = [sum((((x & row).bit_count() & 1) << i) for i, row in enumerate(rows))
                       for x in vectors]
            average = F(sum((-1)**((y & z).bit_count() % 2) for y, z in product(vectors, actions)),
                        len(vectors)**2)
            assert average == F(1, len(set(actions)))
            count += 1
    def sign(x, v):
        return (-1)**((x & v).bit_count() % 2)
    distribution = (0, 3, 12, 15)
    means = [F(sum(sign(x, v) for x in distribution), 4) for v in range(16)]
    assert [v for v, mean in enumerate(means) if mean == 1] == list(distribution)
    for x in range(16):
        assert sum(sign(x, v)*p for v, p in enumerate(means))/16 == F(x in distribution, 4)
    assert (1-15*F(5, 1000))/16 > F(1, 32)
    assert (1-F(5, 1000))/2 > F(49, 100)
    print("二元双线性特征标均值、四比特反演", count, 16)


def affine_product_check():
    """第 10.1 节。在两个三维空间上穷举两仿射函数的积。"""
    size = 3
    v = range(1 << size)

    def value(f, x, y):
        return ((f & (1 | (x << 1) | (y << (size+1)))).bit_count() & 1)

    count = 0
    for f, g in product(range(1 << (2*size+1)), repeat=2):
        def h(x, y):
            return value(f, x, y) * value(g, x, y)
        rows = []
        for j in range(size):
            x = 1 << j
            row = 0
            for k in range(size):
                y = 1 << k
                diff = h(x, y) ^ h(x, 0) ^ h(0, y) ^ h(0, 0)
                expected = ((f >> (1+j) & 1) * (g >> (1+size+k) & 1)
                            ^ (g >> (1+j) & 1) * (f >> (1+size+k) & 1))
                assert diff == expected
                row |= diff << k
            rows.append(row)
        # 三行必有非零线性关系，相当于秩不超过二。
        assert any(((rows[0] if mask & 1 else 0) ^
                    (rows[1] if mask & 2 else 0) ^
                    (rows[2] if mask & 4 else 0)) == 0 for mask in v[1:])
        count += 1
    print("布尔交叉系数矩阵", count)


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


def four_corner():
    """式 (12.7)。用未经归一化的整数和计算两个三点均匀分布的例子。"""
    points = range(3)
    pairs = list(product(points, repeat=2))
    functions = list(product((-1, 1), repeat=3))
    checks = 0
    for signs in product((-1, 1), repeat=len(pairs)):
        mat = dict(zip(pairs, signs))
        direct = sum(mat[x, y] * mat[x, j] * mat[i, y] * mat[i, j]
                     for x, i, y, j in product(points, repeat=4))
        squares = sum(sum(mat[x, y] * mat[x, j] for x in points)**2 for y, j in pairs)
        assert direct == squares >= 0
        for left, right in product(functions, repeat=2):
            value = sum(mat[x, y] * left[x] * right[y] for x, y in pairs)
            # 左边除以 9 的四次方，右边除以 3 的四次方。
            assert value**4 <= 81*direct
            checks += 1
    assert checks == 512 * 64
    print("三个点上的四角不等式", checks)


def projection_trace():
    """引理 13.3。非均匀三点空间，两侧叶数和叶的概率都不同。"""
    I = range(3)
    w = (F(1, 6), F(1, 3), F(1, 2))
    A = (F(3, 4), F(1, 4))
    B = (F(1, 10), F(3, 5), F(3, 10))

    def prod(U, V):
        return [[sum(U[i][k]*V[k][j] for k in I) for j in I] for i in I]

    def inner(x, y):
        return sum(w[i]*x[i]*y[i] for i in I)

    def op(a, rows):
        return [[w[j]*sum(p*x[i]*x[j] for p, leaf in zip(a, rows) for x in leaf)
                 for j in I] for i in I]

    def row(k):
        return tuple(F((k >> i) & 1) for i in I)

    count = 0
    for k in range(8):
        X = [(row(k+i), row(7-k+i)) for i in range(2)]
        Y = [(row(k+2*j), row(k+2*j+3)) for j in I]
        CA, CB = op(A, X), op(B, Y)
        for part in [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)]:
            mass = [sum(w[j] for j in I if part[i] == part[j]) for i in I]
            P = [[w[j]*int(part[j] == part[i])/mass[i] for j in I] for i in I]
            Q = [[int(i == j) - P[i][j] for j in I] for i in I]
            assert prod(P, P) == P

            def cond(x):
                return tuple(sum(w[j]*x[j] for j in I if part[j] == part[i])/mass[i]
                             for i in I)

            total = adaptive = 0
            for p, left in zip(A, X):
                for q, right in zip(B, Y):
                    errors = [abs(inner(x, y)-inner(cond(x), cond(y)))
                              for x, y in product(left, right)]
                    total += p*q*sum(z*z for z in errors)
                    adaptive += p*q*max(errors)
            T = prod(prod(Q, CA), prod(Q, CB))
            assert adaptive**2 <= total == sum(T[i][i] for i in I)
            count += 1
    assert count == 40
    print("有限投影与迹", count)


def status_checks():
    """第 14 节中类方程及短字的有限代数检查，不模拟概率极限。"""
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


if __name__ == "__main__":
    tree_points()
    hyperbolic()
    inverse_roots()
    constants()
    chromatic()
    frame_orbits()
    sparse_channels()
    boolean_moments()
    gradient_checks()
    filtered_collisions()
    four_phases()
    affine_product_check()
    quadratic_bias()
    four_corner()
    projection_trace()
    status_checks()


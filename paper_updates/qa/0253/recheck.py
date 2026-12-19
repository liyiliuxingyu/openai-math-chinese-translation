"""第 253 篇的有限算例和定量递推。只使用标准库，不把抽查当作一般证明。"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt


def profiles(before, after, S, J):
    for q, b in enumerate(before):
        S[b] = max(S[b], sum(y[q] != b for y in after))
        for j in range(q):
            if before[j] == b:
                J[b] = max(J[b], sum(y[q] == y[j] != b for y in after))


def initial(d, M, stats):
    L = d + 2
    centers = [((1 << L)-1) << (i*L) for i in range(M)]
    matrix = []
    for x in range(1 << (L*M)):
        D = min((x ^ z).bit_count() for z in centers)
        matrix.append(tuple(int(D <= d-q) for q in range(d+1)))
    S, J = [0, 0], [0, 0]
    for x, row in enumerate(matrix):
        assert row == tuple(sorted(row, reverse=True))
        neighbors = [matrix[x ^ (1 << i)] for i in range(L*M)]
        profiles(row, neighbors, S, J)
    assert S[0] <= L and S[1] <= L*M and J == [0, 0]
    stats["base_inputs"] += len(matrix)
    return matrix, centers, S, J


def example(stats):
    # M=3, r=2, d=2. 此例只用于构造与递推，不满足第 4 节的大参数条件。
    M, r, d, t = 3, 2, 2, 16
    L, k = d+2, 2*M*M+1
    children = k*r
    edges = {(i, (i+h) % k): h % r for i in range(k) for h in range(1, M*M+1)}
    assert all(((i, j) in edges) != ((j, i) in edges) for i, j in combinations(range(k), 2))
    for I in combinations(range(k), t):
        assert any(len({edges[i, j] for i in I if (i, j) in edges}) > 1 for j in I)
        stats["label_sets"] += 1
    gates = [[j*r+c for (a, j), c in edges.items() if a == i] for i in range(k)]
    assert all(len(g) == M*M and len(set(g) | {i*r, i*r+1}) == M*M+r for i, g in enumerate(gates))
    matrix, blocks, S, J = initial(d, M, stats)

    def parent(x, Q):
        # 元组第 0 位对应第一个谓词，第 Q-1 位对应最强谓词。
        return tuple(int(any(x[i*r][-1] and x[i*r+1][-1] and
                             not any(x[j][Q-q-1] for j in gates[i]) for i in range(k)))
                     for q in range(1, Q))

    def evaluate(x, level):
        if not level:
            return matrix[x]
        width = M*L*children**(level-1)
        mask = (1 << width) - 1
        parts = [evaluate((x >> (c*width)) & mask, level-1) for c in range(children)]
        return parent(parts, d+2-level)

    for level in range(d+1):
        width = M*L*children**level
        assert len(blocks) == M*k**level and not any(evaluate(0, level))
        used = 0
        for b in blocks:
            assert b.bit_count() == L*r**level and b < 1 << width and not (b & used)
            used |= b
            assert all(evaluate(b, level))
            stats["blocks"] += 1
        if level != d:
            blocks = [(b << (2*i*width)) | (b << ((2*i+1)*width)) for b in blocks for i in range(k)]

    # 针对第 1 层的每个子句检查已满足、单个目标失败及单个门控失败的输入。
    states = set()
    for i in range(k):
        x = [0]*children
        x[i*r] = x[i*r+1] = 15
        states.add(tuple(x))
        for j in [i*r, i*r+1] + gates[i]:
            for value in (0, 3, 7, 15):
                y = x[:]
                y[j] = value
                states.add(tuple(y))
    observed_S, observed_J = [0, 0], [0, 0]
    for row in states:
        x = [matrix[w] for w in row]
        before = parent(x, 3)
        after = []
        for j, w in enumerate(row):
            for h in range(M*L):
                x[j] = matrix[w ^ (1 << h)]
                after.append(parent(x, 3))
            x[j] = matrix[w]
        assert all(y[0] >= y[1] for y in after)
        profiles(before, after, observed_S, observed_J)
        stats["flips"] += len(after)
    assert observed_S[0] <= t*S[0]+S[1]+3*J[1]
    assert observed_S[1] <= M*M*S[0]+r*S[1]
    assert observed_J[0] <= t*S[0]+3*J[1]
    assert observed_J[1] <= M*M*J[0]+r*S[1]
    assert min(observed_S + observed_J) > 0


def quantitative(stats):
    for d in range(1, 33):
        for offset in (0, 1, 17):
            M = 9**(d+1) + offset
            k, r, L, t = 2*M*M+1, isqrt(M-1)+1, d+2, 16
            assert (r-1)**2 < M <= r*r
            assert Fraction(k**t * r**t, r**comb(t, 2)) == Fraction(k**16, r**104)
            assert Fraction(k**16, r**104) <= Fraction(3**16, M**20) < 1
            eps = Fraction(max(r, t), M)
            assert eps <= Fraction(2, 3**(d+1))
            a, b, c, e = L, L*M, 0, 0
            U, V = Fraction(L), Fraction(0)
            for j in range(1, d+1):
                a, b, c, e = t*a+b+3*e, M*M*a+r*b, t*a+3*e, M*M*c+r*b
                U, V = (1+eps)*U+3*V, eps*U+3*V
                assert max(a*M, b) <= M**(j+1)*U
                assert max(c*M, e) <= M**(j+1)*V
                assert V <= eps*L*(3**j-1)
                assert U <= L + eps*L*(Fraction(3, 2)*(3**j-1)-j) < 2*L
                stats["levels"] += 1
            A, B = 2*L*M**(d+1), M*M*k**d
            assert max(M*a, b) <= A and Fraction(B, A*A) >= Fraction(2**d, 4*L*L)
            if d == 9:
                assert A == 22*M**10 and Fraction(B, A*A) >= Fraction(128, 121) > 1


def sensitivity(f, n):
    return max(sum(f[x] != f[x ^ (1 << i)] for i in range(n)) for x in range(1 << n))


def block_zero(f):
    # 位掩码表示仍可用于选择敏感块的坐标。
    best = [0]*len(f)
    for mask in range(1, len(f)):
        b = mask
        while b:
            if f[b] != f[0]:
                best[mask] = max(best[mask], 1 + best[mask ^ b])
            b = (b-1) & mask
    return best[-1]


def compositions(stats):
    for i in range(16):
        f = [i >> x & 1 for x in range(4)]
        for j in range(16):
            g = [j >> x & 1 for x in range(4)]
            h = [f[g[x & 3] + 2*g[x >> 2]] for x in range(16)]
            assert sensitivity(h, 4) <= sensitivity(f, 2)*sensitivity(g, 2)
            if not g[0]:
                assert h[0] == f[0]
                assert block_zero(h) >= block_zero(f)*block_zero(g)
                stats["block_products"] += 1
            stats["compositions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    initial(1, 3, counts)
    initial(3, 3, counts)
    example(counts)
    quantitative(counts)
    compositions(counts)
    assert counts["label_sets"] == 969 and counts["blocks"] == 1143
    assert counts["base_inputs"] == 37376 and counts["levels"] == 1584
    print(dict(counts))

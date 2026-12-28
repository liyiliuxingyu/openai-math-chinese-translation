"""第 325 篇。用有理数检验小图上的恒等式，不验证渐近界或一般存在性证明。"""
from fractions import Fraction as R
from itertools import combinations, permutations, product


class M(tuple):
    def __new__(cls, rows):
        a = super().__new__(cls, (tuple(map(R, r)) for r in rows))
        assert a and a[0] and all(len(r) == len(a[0]) for r in a)
        return a

    def __add__(a, b):
        assert len(a) == len(b) and len(a[0]) == len(b[0])
        return M([x+y for x, y in zip(s, t)] for s, t in zip(a, b))

    def __sub__(a, b):
        return a + (-1)*b

    def __rmul__(a, c):
        return M([c*x for x in row] for row in a)

    def __matmul__(a, b):
        assert len(a[0]) == len(b)
        cols = list(zip(*b))
        return M([sum(x*y for x, y in zip(r, s)) for s in cols] for r in a)

    @property
    def T(a):
        return M(zip(*a))

    def tr(a):
        assert len(a) == len(a[0])
        return sum(r[i] for i, r in enumerate(a))

    def pos(a):
        assert a == a.T
        while len(a) > 1:
            if a[0][0] <= 0:
                return False
            a = M([z-row[0]*y/a[0][0] for z, y in zip(row[1:], a[0][1:])]
                  for row in a[1:])
        return a[0][0] > 0

    def inv(a):
        n = len(a)
        aug = [r+s for r, s in zip(a, eye(n))]
        for i in range(n):
            j = next(j for j in range(i, n) if aug[j][i])
            aug[i], aug[j] = aug[j], aug[i]
            v = tuple(x/aug[i][i] for x in aug[i])
            aug = [v if j == i else tuple(y-r[i]*x for x, y in zip(v, r))
                   for j, r in enumerate(aug)]
        ans = M(r[n:] for r in aug)
        assert a @ ans == eye(n)
        return ans


def mat(n, m, f):
    return M([f(i, j) for j in range(m)] for i in range(n))


def eye(n):
    return mat(n, n, lambda i, j: i == j)


def ones(n, m):
    return mat(n, m, lambda i, j: 1)


def center(n):
    return eye(n) - R(1, n)*ones(n, n)


def columns(n, indices):
    return M(eye(n)[k] for k in indices).T


def adj(n, edges):
    return mat(n, n, lambda i, j: (i, j) in edges or (j, i) in edges)


def walks():
    # 有四个顶点、十二条半边。既有确定的配偶，也有在未决集上的均匀平均。
    C = mat(4, 12, lambda i, j: j//3 == i)
    I = eye(4)
    edges = {(0, 3), (1, 6), (4, 9)}
    S = sorted(set(range(12)) - {x for e in edges for x in e})
    T = columns(12, S)
    P = adj(12, edges) + R(1, len(S))*(T @ ones(len(S), len(S)) @ T.T)
    D = C @ P @ P @ C.T
    A = C @ P @ C.T
    assert D == 3*I - C @ T @ center(len(S)) @ T.T @ C.T
    assert P @ P @ P == P
    assert C @ P @ P @ (C.T @ C-eye(12)) @ P == (D-I) @ C @ P
    # 从有序半边逐步走，同时用顶点上的二阶递推独立求系数。
    Q = [I, A, A @ A-D]
    state = C @ P
    for j in range(1, 10):
        if j > 2:
            Q.append(A @ Q[-1] - (D-I) @ Q[-2])
        assert state @ C.T == Q[j]
        assert all(sum(r) == 3*2**(j-1) for r in Q[j])
        state = state @ (C.T @ C - eye(12)) @ P
    return len(Q)-1


F = M([[0, 1], [1, 0]])


def averages(D, B, H0):
    # 第 5 节的 C 无须对称，另检验第 7 节的三条全体配对公式与限制配对公式。
    n = len(D)
    L = range(n)
    C = center(n) @ mat(n, n, lambda i, j: (2*i*i+3*j+i*j*j) % 11) @ center(n)
    assert C.T != C
    D2 = D @ D
    r = center(n) @ M([[1], [0], [3], [-2], [1], [5]])
    xy = (M([[0], [2], [3], [-1], [1], [1]]), M([[4], [0], [3], [2], [2], [7]]))

    def numerator(A, C):
        return A.tr()*C.tr() + (A @ C).tr() - 2*sum(A[i][i]*C[i][i] for i in L)

    sums = [0]*6
    values = {}
    for u, v in permutations(L, 2):
        I = columns(n, [u, v])
        A, K, Cp = [I.T @ T @ I for T in (D, D2, C)]
        Rp = I.T @ r
        terms = ((H0 @ A).tr(), (B @ A).tr(), (F @ A @ F @ Cp).tr(),
                 (F @ A @ F @ K).tr(), (F @ K @ F @ K).tr(),
                 (Rp.T @ F @ K @ F @ Rp).tr())
        sums = [a+b for a, b in zip(sums, terms)]
        values[u, v] = (xy[0].T @ I @ F @ A @ F @ I.T @ xy[1]).tr()
    assert sums == [0, 2*n*D.tr(), 2*numerator(D, C), 2*numerator(D, D2),
                    2*numerator(D2, D2), 2*numerator(D2, r @ r.T)]
    count = 0
    for m in range(2, n+1):
        for S in combinations(L, m):
            I = columns(n, S)
            x, y = (I.T @ v for v in xy)
            T = I.T @ D @ I
            right = T.tr()*(x.T @ y).tr() + (x.T @ T @ y).tr()
            right -= 2*sum(T[i][i]*x[i][0]*y[i][0] for i in range(m))
            assert sum(values[u, v] for u, v in permutations(S, 2)) == 2*right
            count += 1
    return count


def expose(sign):
    # 六边形，每个顶点还有一条未决半边。第 4 节容许平行边。
    n = 6
    h = R(1, 5)
    m = h/(1-h*h)
    z = 1/h+2*h
    Id = eye(n)
    Pi = center(n)
    cycle = adj(n, {(i, (i+1) % n) for i in range(n)})

    def inverse(A, L):
        P = z*Id - sign*A - h*L
        assert P.pos() and A @ ones(n, 1) == 3*ones(n, 1)
        return Pi @ ((1/m)*P.inv()) @ Pi

    Ae = cycle + R(1, n)*ones(n, n)
    W = inverse(Ae, Pi)
    D = Pi.T @ W @ Pi - Pi
    d2 = D @ D
    B = eye(2) + R(1, n-2)*ones(2, 2)
    H0 = -sign*h*(F @ B)
    assert (m*((h*eye(2)-sign*F) @ B)).inv() + B.inv() == H0.inv()
    assert averages(D, B, H0) == 57
    count = 0
    for u, v in permutations(range(n), 2):
        S = sorted(set(range(n)) - {u, v})
        T = columns(n, S)
        I = columns(n, [u, v])
        t = T @ ones(n-2, 1)
        Anew = cycle + I @ F @ I.T + R(1, n-2)*(t @ t.T)
        Q = T @ center(n-2) @ T.T
        U = Pi @ I
        assert Q == Pi-U @ B @ U.T
        assert Anew == Ae+U @ F @ B @ U.T
        W1 = inverse(Anew, Q)
        A, K, J = [I.T @ Z @ I for Z in (D, d2, d2 @ D)]
        H = (H0.inv()+A).inv()
        assert W1 == W-W @ U @ H @ U.T @ W
        D1 = Q @ W1 @ Q-Q
        assert D1 == Q @ (D-D @ I @ H @ I.T @ D) @ Q
        assert Q @ W1 == Q @ (W-D @ I @ H @ I.T @ W)
        V = K-A @ B @ A
        dy = -(B @ A).tr() - (H @ V).tr()
        dx = -2*(B @ K).tr()+(B @ A @ B @ A).tr()
        dx -= 2*(H @ (J-A @ B @ K-K @ B @ A+A @ B @ A @ B @ A)).tr()
        dx += (H @ V @ H @ V).tr()
        assert (D1-D).tr() == dy
        assert (D1 @ D1-d2).tr() == dx
        for i, j in combinations(S, 2):
            f = columns(n, [i])-columns(n, [j])
            r = D @ f
            a, b = I.T @ r, I.T @ D @ r
            dg = -(a.T @ B @ a).tr()-2*(a.T @ H @ b).tr()
            dg += 2*(a.T @ H @ A @ B @ a).tr()+(a.T @ H @ V @ H @ a).tr()
            assert (f.T @ (D1 @ D1-d2) @ f).tr() == dg
            count += 1

    # 将对径点同时配对。参考矩阵是一个独立选取的压缩矩阵，不假定它可逆。
    Pf = adj(n, {(0, 3), (1, 4), (2, 5)})
    Wf = inverse(cycle+Pf, 0*Id)
    ref = Pi + R(1, 10)*cycle @ Pi
    E = W-ref
    Hf0 = -sign*h*(Pf @ Pi)
    Hf = Hf0 @ (Id+D @ Hf0).inv()
    Hr = Hf0 @ (Id+(ref-Pi) @ Hf0).inv()
    assert Wf == W-W @ Hf @ W
    assert Hf-Hr == (-1)*Hf @ E @ Hr
    Z = Hr @ ref
    tail = E-E @ Z
    Ef = Wf-(ref-ref @ Hr @ ref)
    assert Ef == E-E @ Z-Z.T @ E+Z.T @ E @ Z-tail.T @ Hf @ tail
    return count


def switches():
    # K_{3,3} 改为三棱柱图，直接检验第 9 节的严格谱条件。
    edges = set(product(range(3), range(3, 6)))
    A = adj(6, edges)
    new = adj(6, edges-{(0, 3), (1, 4)} | {(0, 1), (4, 3)})
    U = columns(6, [0, 3])-columns(6, [4, 1])
    assert new == A-U @ F @ U.T
    assert new @ ones(6, 1) == 3*ones(6, 1)
    B = columns(6, range(5))-columns(6, [5]*5)
    for G, good in [(A, False), (new, True)]:
        form = B.T @ (8*eye(6)-G @ G) @ B
        assert form == 8*(B.T @ B)-(G @ B).T @ (G @ B)
        assert form.pos() == good


def tilt():
    # K6 的两个有理正交单位特征向量。人为分别指定两个倾斜指标，仅查平均公式。
    # 此处不要求这些指标由论文中的渐近截断参数得到。
    n, d, s, J, B = 6, 5, 4, 2, 256
    signs = (1, -1)
    G = ones(n, n)-eye(n)
    V = R(1, 2)*M([[1, -1, 1, -1, 0, 0], [1, 1, -1, -1, 0, 0]])
    assert V @ V.T == eye(2) and V @ G == (-1)*V
    cov = eye(2)-R(1, d)*F
    K = {t: R(1, d-2)*(t*d*F-s*eye(2)) for t in signs}
    for t in signs:
        assert (d-2)*K[t].inv() == s*eye(2)+t*d*F
    vals = [V @ columns(n, g) for g in permutations(range(n), 2)]
    N = len(vals)
    zero = 0*eye(2)
    col = [0]*N
    row = [0]*N
    uniform = {t: zero for t in signs}
    tiltmean = dict(uniform)
    for a, X in enumerate(vals):
        for b, Y in enumerate(vals):
            weight = 1-R(2*n, B*J)*sum((X @ K[t] @ Y.T)[i][i] for i, t in enumerate(signs))
            assert weight > 0
            row[a] += weight
            col[b] += weight
            for t in signs:
                H = (X-Y) @ K[t] @ (X-Y).T
                uniform[t] = uniform[t]+H
                tiltmean[t] = tiltmean[t]+weight*H
    assert row == col == [N]*N
    for t in signs:
        ideal = R(-4*(s+t), (d-2)*n)
        assert R(2, n)*(K[t] @ cov).tr() == ideal
        assert uniform[t] == N*N*ideal*eye(2)
        shift = [R(4, B*J*n)*(K[t] @ cov @ K[u] @ cov).tr() for u in signs]
        assert tiltmean[t] == N*N*mat(2, 2, lambda i, j: (ideal+shift[i]) if i == j else 0)
    return N*N


def seeds():
    p = 11
    seeds = list(product(range(p), repeat=2))
    for i, j in combinations(range(1, 6), 2):
        assert {((a*i+b) % p, (a*j+b) % p) for a, b in seeds} == set(seeds)
    return len(seeds)



def scales():
    # 只在 n 的幂指数上运算，所有有限小数都作为准确的有理数读入。
    a = R(1, 10000)
    l0 = R(2, 3)+R(".15")*a
    b = R(1, 3)+R(".345")*a
    alpha = -R(1, 3)+a/2
    v = R(".125")*a
    trunc = l0/2-R(".29")*a
    f = b-l0
    assert f < 0 and 3*b/2-l0 < 0 and f+trunc == -R(".02")*a
    assert f+v-alpha < 0
    assert f+l0/2 == R(".27")*a and alpha+l0/2 == R(".575")*a
    e = -R(2, 3)+a
    M = R(1, 3)+10*a
    J = R("1.6")*a
    W = -R(2, 3)+100*a
    rel = e+1-M
    ratios = [M-J-1-e, M-R(".1")+3*W/2-e, M/2+3*W/2-e,
              M-R(1, 2)-W/4-rel, -R(".02")-rel, 2*M-1]
    assert ratios == [R("7.4")*a, -R(".1")+159*a, -R(1, 6)+154*a, -6*a,
                      -R(".02")+9*a, -R(1, 3)+20*a]
    assert ratios[0] > 0 > max(ratios[1:])
    assert e < M-1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("walk lengths", walks(), "surviving contrast checks", [expose(t) for t in (1, -1)])
    switches()
    scales()
    print("strict spectral test OK, edge pairs", tilt(), "seeds", seeds())

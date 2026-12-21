"""第 285 篇的有限代数核对。只使用小的二进有理数与有理向量。"""
from fractions import Fraction
from itertools import product


def sq(z):
    return z.real**2+z.imag**2


def re_inner(x, y):
    # 复内积对第一个变元线性
    return (x*y.conjugate()).real


def modes():
    # 平坦坐标片中取单一空间频率 (p,q)，配上有限角向三角多项式。
    # 每个实部和虚部以二的幂为分母，以下有穷和远小于二进浮点的精确整数上限。
    cases = local = boundaries = tails = 0
    for p, q, lam in product(range(-2, 3), range(-2, 3), (-3, -1, 0, 2)):
        dz, db = (1j*p+q)/2, (1j*p-q)/2
        assert sq(dz) == sq(db) == (p*p+q*q)/4
        w = {j: complex((j*j+p+4)%5-2, (j+q+8)%7-3) for j in range(-5, 6)}

        def a(j, coeff):
            return dz*coeff.get(j-1, 0)+db*coeff.get(j+1, 0)-1j*lam*coeff.get(j, 0)

        def d(j):
            return sq(dz*w.get(j, 0))

        def correction(j):
            return re_inner(1j*lam*w.get(j+1, 0), dz*w.get(j, 0))

        def pairing(j):
            return re_inner(a(j+1, w), dz*w.get(j, 0)-db*w.get(j+2, 0))

        for j in range(-8, 8):
            x = a(j, w)+1j*lam*w.get(j, 0)
            y = 1j*(dz*w.get(j-1, 0)-db*w.get(j+1, 0))
            assert sq(x)+sq(y) == 2*(d(j-1)+d(j+1))
            assert d(j)-d(j+2) == pairing(j)+correction(j)-correction(j+1)
            local += 1
        # 式 (4) 的 E=M 模型。平方前区分左端减去谱修正项的正负。
        norm_a = sum(sq(a(j, w)) for j in range(-6, 7))
        norm_grad = sum(4*d(j) for j in w)
        for m in range(-6, 7):
            lhs = d(m)/2+d(m+1)-lam*lam*sq(w.get(m+1, 0))/2
            assert lhs <= 0 or lhs*lhs <= norm_a*norm_grad
            for n in range(m+2, 7):
                total = sum(pairing(j) for j in range(m, n+1))
                assert (d(m)+d(m+1)-d(n+1)-d(n+2)
                        == total+correction(m)-correction(n+1))
                boundaries += 1
                # 有限尾和的四个端点项。对一般输入保留区间内的 Af。
                segment = {j: w[j] for j in w if m <= j <= n}
                ends = {m-1: db*w.get(m, 0), m: -dz*w.get(m-1, 0),
                        n: -db*w.get(n+1, 0), n+1: dz*w.get(n, 0)}
                for k in range(-7, 8):
                    assert (a(k, segment) == ends.get(k, 0)
                            + (a(k, w) if m <= k <= n else 0))
                    tails += 1
        cases += 1
    return cases, local, boundaries, tails


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def reflections():
    count = 0
    for normal in [(1, 0), (0, 1), (3, 4), (-5, 12)]:
        def reflect(v):
            t = Fraction(2*dot(normal, v), dot(normal, normal))
            return tuple(x-t*y for x, y in zip(v, normal))
        for offset, p, v in product((-2, 0, 3), product(range(-2, 3), repeat=2),
                                     [(1, 0), (0, -1), (Fraction(3, 5), Fraction(4, 5))]):
            d = tuple(Fraction(2*offset*i, dot(normal, normal)) for i in normal)
            x = tuple(a+b for a, b in zip(reflect(p), d))
            assert reflect(reflect(v)) == v and dot(reflect(v), reflect(v)) == 1
            assert dot(p, reflect(v)) == dot(x, v)-dot(d, v)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print("modes, local checks, sums, projected tail coefficients", modes())
    print("affine reflection phases", reflections())

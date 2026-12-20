"""第 267 篇若干有限算例。仅需 Python 标准库，不是全文的证明验证。"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def times(c, x):
    return tuple(c*a for a in x)


def orthogonalize(xs):
    basis = []
    for x in xs:
        for y in basis:
            x = minus(x, times(Q(dot(x, y), dot(y, y)), y))
        if dot(x, x):
            basis.append(x)
    return basis


def gram(xs):
    return [[dot(x, y) for y in xs] for x in xs]


def det(a):
    if not a:
        return 1
    return sum((-1)**i * x * det([r[:i]+r[i+1:] for r in a[1:]])
               for i, x in enumerate(a[0]))


def moments():
    """比较差分的两种协方差构造、正交化高度积与 Gram 行列式。"""
    count = deficient = 0
    for dimension in (2, 3, 5, 9):
        for k in range(2, 7):
            points = [tuple((i*i+2*i*j+5*j*j) % 13 for j in range(dimension))
                      for i in range(k)]
            for repeated in (False, True):
                if repeated:
                    points[-1] = points[0]
                v = [minus(x, points[0]) for x in points[1:]]
                g = gram(v)
                basis = orthogonalize(v)
                volume2 = det(g)
                if len(basis) < k-1:
                    assert volume2 == 0
                    deficient += 1
                else:
                    assert volume2 == prod(dot(x, x) for x in basis) > 0
                for delta in (Q(1, 7), Q(1, 2), Q(2)):
                    # 把每个独立噪声写成一个附加坐标，先作差，再算协方差。
                    lifted = [x + tuple(delta*(i == j) for j in range(k))
                              for i, x in enumerate(points)]
                    a = gram([minus(x, lifted[0]) for x in lifted[1:]])
                    b = [[c + delta**2*(1+(i == j)) for j, c in enumerate(row)]
                         for i, row in enumerate(g)]
                    assert a == b
                    assert det(b) > volume2 >= 0
                    count += 1
    return count, deficient


def reflection():
    """对含空矩阵、秩亏矩阵的有限组数据检查反射与残差分解。"""
    count = 0
    for d in range(2, 8):
        rows = [tuple((i+1)*(j+1) % 5 for j in range(d))
                for i in range(d-1)]
        for size in range(d):
            matrix = rows[:size] + [rows[0]]*int(size > 0) + [(0,)*d]
            if size == 0:
                matrix = []
            basis = orthogonalize(matrix)
            total = 0
            for j in range(d):
                s = tuple(int(i == j) for i in range(d))
                v = s
                for y in basis:
                    v = minus(v, times(Q(dot(v, y), dot(y, y)), y))
                u = minus(s, v)
                other = minus(u, v)
                assert dot(u, v) == 0 and dot(v, v) == 1-dot(u, u)
                assert dot(other, other) == 1
                assert [dot(x, s) for x in matrix] == [dot(x, other) for x in matrix]
                assert dot(minus(s, other), minus(s, other)) == 4*dot(v, v)
                total += dot(u, u)
                count += 1
            # 标准基的均匀分布也有二阶矩 I/d。这里只检验二阶矩恒等式。
            assert total == len(basis)
    assert Q(1, 2) + Q(1, 8)/(1-Q(1, 100)) == Q(62, 99) < Q(2, 3)
    assert Q(1, 2) + Q(1, 16)/Q(3, 4) == Q(7, 12)
    assert Q(1, 2) + Q(1, 16)/Q(1, 2) == Q(5, 8)
    return count


def radii():
    """在两种球面指数及立方体指数下逐项核算余量与半径的幂次。"""
    count = 0
    for d in range(16, 97):
        n = d // 2
        for p, beta, gap in (
            (d//8, Q(d-1, 2), Q(d, 4)+Q(3, 2)),
            (d//8, Q(d, 2), Q(d, 4)+Q(3, 2)),
            (n//4, Q(3*n, 4), Q(n, 4)+2),
        ):
            for m, j in product(range(1, p+1), range(p-1)):
                assert beta-j-m >= gap > 0
                norm = (beta*p-m*(p-1))/p
                assert norm + m*(1-Q(1, p)) == beta
                assert beta > m+p-2
                count += 1
        if d >= 17:
            a, q = Q(d-1, 2), (d-1)//8
            assert q >= 2 and 16*q >= d and a*3 >= d
            assert a-(q-2)-q >= Q(d-1, 4)+2
            assert Q(q)/(a-(q-2)-q) <= Q(1, 2)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言运行")
    pairs, rank_deficient = moments()
    print(f"协方差 {pairs} 组，噪声加入前秩亏的元组 {rank_deficient} 个")
    print(f"反射 {reflection()} 组，概率常数 3 个，参数与半径指数 {radii()} 组")

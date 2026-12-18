"""精确复算第 228–231 篇的四个有限例子。仅使用 Python 标准库。

在仓库根目录运行 python -I -B paper_updates/qa/0228/recheck.py。
先核对两个版本的有关式子，再用独立的有限计算检验结果。
这些计算不构成对一般性定理或算法复杂度的验证。
"""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def check(condition, name):
    if not condition:
        raise ValueError(name)


def compare(n, section, *formulas):
    for source in [ROOT / f"original/{n:04d}/build", ROOT / f"translated/{n:04d}"]:
        path = source / ("" if n == 230 else "sections") / (section + ".tex")
        text = "".join(path.read_text(encoding="utf-8").split())
        for formula in formulas:
            check("".join(formula.split()) in text, (path, formula))


def factorial_lift():
    compare(228, "signatures", r"\frac{x_s!\,y_s!}{b_s!}",
            r"\(3\)", r"\(2\)", r"\(h\equiv1\)", r"\(p=5\)",
            r"6a^2+12ab+8b^2.", r"\begin{smallmatrix}6&6\\6&8\end{smallmatrix}", r"\(12\)")
    # 第一个单元格的三个行元素已选。其余依次为第一格的列元素、
    # 第二格的行元素、第二格的列元素。按有序选取复核整个二次型。
    weights = [Fraction(0) for _ in range(3)]
    for pair in permutations(range(7), 2):
        y = sum(i < 3 for i in pair)
        u = sum(3 <= i < 5 for i in pair)
        v = 2 - y - u
        weights[2-y] += Fraction(factorial(3) * factorial(y) * factorial(u) * factorial(v),
                                 factorial(3) * factorial(2))
    a, b, c = weights
    check(weights == [6, 12, 8] and a*c - (b/2)**2 == 12, weights)
    print("228: 42 ordered pairs, (6, 12, 8), det = 12")


def truncated_inverse():
    compare(229, "construction", r"N=1+n\binom{2s}{2}",
            r"E=1+\binom N2+n(N-1)", r"(t^r-1)^{-1}=-\sum_{j=0}^{\lfloor(E-1)/r\rfloor}t^{rj}",
            r"\frac{(1+t)^{i(r-q-1)}}{t^r-1}", r"$n(N-1)$")
    # 引出译者注的最小参数。用多项式乘法验证具体逆元。
    n = s = r = 1
    N = 1 + n*comb(2*s, 2)
    E = 1 + comb(N, 2) + n*(N-1)
    exponents = list(range(0, E, r))
    check((N, E, exponents) == (2, 3, [0, 1, 2]), "parameters")
    check(exponents[-1] > n*(N-1), "scope of the exponent bound")
    for prime in (2, 3, 5, 7):
        coefficients = [0] * (E + r)
        for i in exponents:
            coefficients[i] += 1
            coefficients[i+r] -= 1
        check([a % prime for a in coefficients[:E]] == [1, 0, 0], prime)
    print("229: N = 2, E = 3, inverse contains t^2; n(N-1) = 1")


def commutator():
    compare(230, "iterated-integrals", r"\mathcal J_i(a)(z)=\int_0^z\frac{a(t)}{t+i}\,dt.",
            r"h_{iw}=\mathcal J_i(h_w)", r"h_{12}(z)-h_{21}(z)=-\frac{z^3}{24}+O(z^4)")
    compare(230, "construction", r"\frac{(-1)^{r-q-1}}{r\,i^{\,r-q}}")
    # 递推解 (z+i)b'=a，b(0)=0，并与显式矩阵给出的前四项比较。
    def integrate(i, a):
        b = [Fraction(0)]
        for j in range(len(a)-1):
            b.append((a[j] - j*b[j]) / (i * (j+1)))
        return b

    def matrix(i, a):
        return [sum((a[q]*Fraction((-1)**(r-q-1), r*i**(r-q)) for q in range(r)),
                    Fraction(0)) for r in range(len(a))]

    e = [Fraction(1), 0, 0, 0]
    for apply in (integrate, matrix):
        u = apply(1, apply(2, e))
        v = apply(2, apply(1, e))
        check([x-y for x, y in zip(u, v)] == [0, 0, 0, Fraction(-1, 24)], (u, v))
    print("230: [1,2] at z^0 through z^3: (0, 0, 0, -1/24)")


def domain_example():
    compare(231, "encoding", r"a=x^{-1},\qquad b=a^{-1},\qquad \Phi=b+1.",
            r"L_h=\begin{pmatrix}1&-h\\0&1\end{pmatrix}",
            r"L_h=\begin{pmatrix}L_g&v_g\\u_g&0\end{pmatrix}",
            r"J_\Phi=\begin{pmatrix}L_\Phi&v_\Phi\\u_\Phi&0\end{pmatrix}",
            r"\det L_a=-x,\qquad \det L_b=1,\qquad \det J_\Phi=-(x+1)")
    # 直接构造矩阵束的整数值。递归按行展开行列式，不依赖 Schur 补。
    def det(A):
        if not A:
            return 1
        return sum((-1)**j * c * det([row[:j]+row[j+1:] for row in A[1:]])
                   for j, c in enumerate(A[0]) if c)

    def leaf(x):
        return [[1, -x], [0, 1]], [1, 0], [0, 1]

    def augment(triple):
        A, u, v = triple
        return ([row + [c] for row, c in zip(A, v, strict=True)] + [u + [0]],
                [0]*len(A) + [-1], [0]*len(A) + [1])

    def plus(left, right):
        A, u, v = left
        B, w, y = right
        return ([row + [0]*len(B) for row in A] + [[0]*len(A) + row for row in B],
                u + w, v + y)

    # x 仅出现一次且至多一次幂。以下三项都是仿射多项式。
    for x in (-3, -1, 0, 1, 4):
        a = augment(leaf(x))
        b = augment(a)
        J = augment(plus(b, leaf(1)))
        check((det(a[0]), det(b[0]), det(J[0])) == (-x, 1, -(x+1)), x)
    print("231: det(L_a), det(L_b), det(J_Phi) at zero: (0, 1, -1)")


if __name__ == "__main__":
    factorial_lift()
    truncated_inverse()
    commutator()
    domain_example()


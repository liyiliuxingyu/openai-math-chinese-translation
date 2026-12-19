"""第 244 篇。独立复算附录的有限有理数证书和第三节的循环选取例。

仅使用标准库和精确有理数。程序不验证解析归约和主定理。
"""
from fractions import Fraction as Q
from itertools import pairwise, product
from math import comb, factorial
from pathlib import Path
import re


class Poly(tuple):
    """Q[X] 按升幂存储。"""

    def __new__(cls, seq):
        a = list(map(Q, seq)) if isinstance(seq, (list, tuple)) else [Q(seq)]
        while a and not a[-1]:
            a.pop()
        return tuple.__new__(cls, a)

    def __add__(self, other):
        b = Poly(other)
        out = [Q(0)] * max(len(self), len(b))
        for values in (self, b):
            for i, v in enumerate(values):
                out[i] += v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly([-c for c in self])

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = Poly(other)
        out = [Q(0)] * (len(self) + len(b))
        for i, c in enumerate(self):
            for j, d in enumerate(b):
                out[i+j] += c*d
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n in (0, 1, 2, 3, 4, 5, 6)
        result = Poly(1)
        for _ in range(n):
            result *= self
        return result

    def __call__(self, t):
        return sum((c*t**i for i, c in enumerate(self)), Q(0))


X = Poly([0, 1])
x = 1-X
p = Poly(".26424112 .16053514 .05751895 .01313705 .00456774".split())
v = Poly("1.73575888 -.52832269 -.16191093 -.03442938 -.01109588".split())
k = Poly(".0767 .0564 .0142 .0246".split())
H0 = Poly([".394", 0, "-.42", ".04"])
A, B, d0 = Q("1.6"), Q(".4"), Q(".52")
eps, sigma = Q(".0000075"), Q(".0002")


def interpolation():
    for i in range(5):
        t = Q(i, 4)
        for order in (12, 13):
            def series(j):
                return sum((t-1)**n / (factorial(n)*(n+j)) for n in range(order+1))
            assert abs(p(t)-series(2)) < Q("2.343560e-9")
            assert abs(v(t)-3+2*series(1)) < Q("2.344324e-9")
    assert Q(512, 3)*Q("4e-9")+Q(".0045")/840 == Q(31709, 5250000000) < eps
    assert Q(512, 3)*Q("4e-9")+Q(".0045")/360 == Q(9887, 750000000) < 2*eps
    assert p(1) == Q(".5") and v(1) == 1 and k(1) == Q(".1719") and H0(1) == Q(".014")
    assert min(p) > 0 and max(v[1:]) < 0 and min(k) > 0
    for line in ("3.64 0 27.3", "8.76 0 65.7", "3.848 .52 36.66",
                 "4.848 .52 44.16", "2.625 0 19.6875", "2 0 15"):
        dp, dv, limit = map(Q, line.split())
        assert (dp+2*dv)*eps == limit/10**6 < sigma
    assert (3*15+Q("1.1")*30+2*Q("7.5")+30)/10**6 == Q(".000123") < sigma


def first(s):
    c, d = 1-s*p, (d0, B)[s]
    N, ell, h = c-(1-s)*k, c+1-v+s*p*x, A+B*d
    u, u1 = d/h, (2-s)*(1+d)/(2*h)
    Y = N-p*((2-s)*x+Q((2-s)**2)/Q("6.4"))
    Yprime = N+p*(A*X**2-2)
    return {
        "T_k": 4*k-(p+eps)*(1+k)**2,
        "T_1": 1-p-Q("1.12")*p*(1+x)+B*p**2*X*(1+x),
        "T_2": ((1-p)**2-Q(".38")*p*X+p*x)*(1+x)-2*x*(1-p),
        "Q_0(u_0)": N-d*v+p*u*(h*u-2*d),
        "Q_0(X)": N-d*v+p*X*(h*X-2*d),
        "Q_1": N-(2-s)*p*x-d*(c*p-ell)-h*p*u1**2,
        "Y-H_0": Y-H0, "Y-.25": Y-Q(".25"),
        "Y'+.52k-H_0": Yprime+d0*k-H0, "Y'-.25": Yprime-Q(".25"),
    }


def triple(s, i):
    c = 1-s*p
    N, ell = c-(1-s)*k, c+1-v+s*p*x
    j, a, b = c*(H0 if not s else Q(".25")), (2-s)*p*x, (2-s)*p*X
    f, Z = 2*p*X, p*X**2
    e, e2, t = Q(i, 3), Q(i*(i-1), 6), int(i == 3)
    b0 = Z*((A*v+B*N)*e2+A*f*t)-sigma*X**2*e2
    b1 = ((j-a)*v+N*ell+((j-a)*f-b*v-N*b)*e-b*f*e2
          -Z*((A*(v-c*p)+B*j)*e2+A*f*t)-sigma)
    b2 = (a-j)*(v-c*p)-j*ell+((a-j)*f+b*(v-c*p)+j*b)*e+b*f*e2
    return b0, b1, b2


def third():
    families = {}
    degrees = (((-1, 9, 9), (-1, 10, 10), (10, 10, 10), (11, 11, 9)),
               ((-1, 9, 13), (-1, 10, 13), (10, 14, 13), (11, 14, 12)))
    for s in range(2):
        c, ell = 1-s*p, 2-v-s*p*X
        j, N = c*(H0 if not s else Q(".25")), c-(1-s)*k
        triples = [triple(s, i) for i in range(4)]
        for i, (b0, b1, b2) in enumerate(triples):
            assert tuple(len(z)-1 for z in (b0, b1, b2)) == degrees[s][i]
            families[s, i] = {
                "B_1": b1, "B_2": b2, "B_1+B_2": b1+b2, "B_0-B_2": b0-b2,
                "D'": 4*b0*b2-b1*b1, "S'": b0+b1+b2,
            }
        # 关于 X 精确比较多项式。η、r 的次数至多 3、2，故 4 × 3 个点足够。
        for eta, r in product([Q(n, 3) for n in range(4)], (0, Q(1, 2), 1)):
            w = X*eta
            value = (((j-(2-s)*p*(x+w))*r+A*p*w*w)*((1-r)*(v+2*p*w)+c*p*r)
                     +(N-j*r)*((ell-(2-s)*p*w)*r+B*p*w*w)-sigma*(r+w*w))
            assert value == sum(comb(3, i)*eta**i*(1-eta)**(3-i)*(a+b*r+d*r*r)
                                for i, (a, b, d) in enumerate(triples))
    return families


def bernstein(poly, low, high):
    # 先作仿射变量替换，再按普通幂到 Bernstein 基的变换逐项求系数。
    assert 0 <= low < high <= 1 and len(poly) <= 7
    u = poly(Poly([low, high-low]))
    return [sum(a*Q(comb(i, j), comb(6, j)) for j, a in enumerate(u) if j <= i)
            for i in range(7)]


def verify_tail(s, i, T, n):
    degree, bounds = {
        (0, 2): (20, [-930, -11, -1, 0, 0]),
        (0, 3): (22, [-1070, -180, -2, -1, 0]),
        (1, 2): (28, [-1312, -18, -1, -1, -1]),
        (1, 3): (28, [-8240, -1560, -29, -1, -1]),
    }[s, i]
    assert len(T) == degree+1
    for start, target in zip(range(n, n+25, 5), bounds, strict=True):
        assert sum(min(0, x) for x in T[start:start+5])*10000 >= target
    return Q(sum(bounds), 10000)

def read_tables(path):
    text = path.read_text(encoding="utf-8")
    tables = re.findall(r"\\endfoot(.*?)\\end\{longtable\}", text, re.S)
    assert len(tables) == 2
    result = []
    for name, table in zip(("first", "third"), tables):
        values = text.split(r"\label{eq:cert-"+name+"-bernstein-lower}")[0]
        bounds = [int(x) for x in re.findall(r"-?\d+", values.rsplit(r"\begin{gathered}", 1)[1])]
        rows = []
        for raw, bound in zip(table.strip().splitlines(), bounds, strict=True):
            raw = raw.replace("$", "").replace(r"\begin{gathered}", "").replace(r"\end{gathered}", "")
            row = raw.replace("\\\\", "").strip().split("&")
            powers = tuple(map(int, row[-1].strip("()").split(",")))
            splits = tuple(d0/(A+B*d0) if t == "u_0" else Q(t) for t in row[2].split(","))
            rows.append((row[:-2], splits, int(row[-2]), powers, Q(bound, 10**6)))
        result.append(rows)
    assert list(map(len, result)) == [14, 21]
    return result


def scalar_checks():
    root = Path(__file__).resolve().parents[2]
    tables = read_tables(root/"original/0244/build/sections/certificates.tex")
    assert tables == read_tables(root/"translated/0244/sections/certificates.tex")
    interpolation()
    polys = third()
    checked, intervals = 0, 0
    for group, table in enumerate(tables):
        minima = []
        for row, splits, scale, powers, floor in table:
            if group == 0:
                key, side, _ = row
                targets = [(first(int(side.replace("--", "0")))[key], None)]
            else:
                s, indices, _, key = row
                targets = [(polys[int(s), i][key], (int(s), i)) for i in map(int, indices.split(","))]
            short = Poly([Q(a, 10**scale) for a in powers])
            n = len(powers)-1
            assert len(short) == n+1
            for T, pair in targets:
                assert len(T) <= 29
                for j in range(n):
                    assert T[j] >= short[j], (key, pair, j)
                assert sum(min(0, a) for a in T[n:]) >= short[n], (key, pair)
                if key == "D'":
                    assert verify_tail(*pair, T, n) >= short[n]
                checked += 1
            actual = min(c for a, b in pairwise(splits) for c in bernstein(short, a, b))
            intervals += len(splits)-1
            assert actual >= floor > 0, (key, actual, floor)
            if group == 0 and key != "T_k":
                assert actual > sigma
            minima.append(actual)
        if group == 0:
            assert minima[0] == Q(73, 640000) and minima[12] == Q(27341, 76800000)
        else:
            assert min(minima) == minima[8] == Q(193875074979, 3200000000000000)
    assert (checked, intervals) == (36, 40)
    print("两表 35 行、36 个多项式下界，40 个子区间、280 个 Bernstein 系数，20 个负尾分块和均通过。")


def cyclic_checks():
    trials, outcomes = 0, 0
    grid = sorted({Q(a, b) for b in range(2, 14) for a in range(1, b)})
    for d, xi in product(range(1, 11), grid):
        expected = d*xi
        low = int(expected)
        delta = expected-low
        marginals = [Q(0)]*d
        total = actual = Q(0)
        for h, prob in ((low, 1-delta), (low+1, delta)):
            if not prob:
                continue
            assert 0 <= h <= d
            for start in range(d):
                chosen = {(start+i) % d for i in range(h)}
                assert len(chosen) == h
                total += prob/d
                actual += len(chosen)*prob/d
                for t in chosen:
                    marginals[t] += prob/d
                for flag in range(min(d, 2)):
                    for m in (0, 1, 7):
                        excess = flag*(m+1)-d*m-h-(flag-d)*(m+xi)
                        assert excess == flag*(1-xi)+d*xi-h < 2
                outcomes += 1
        assert total == 1 and actual == expected and marginals == [xi]*d
        trials += 1
    print("循环区间核验", trials, "组参数，", outcomes, "个带起点的正概率结果。")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请关闭 Python 优化模式以保留断言。")
    scalar_checks()
    cyclic_checks()

"""第 232–233 篇的局部算式及有限样本复核。不验证一般定理。"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, pairwise, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def sources(index, name, *parts):
    for side in ("original", "translated"):
        d = ROOT / side / f"{index:04d}"
        if side == "original":
            d = d / "build/source"
        source = "".join((d / (name + ".tex")).read_text(encoding="utf-8").split())
        for part in parts:
            assert "".join(part.split()) in source, (side, name, part)


def tag_bound():
    sources(232, "sections/03-events", r"\lambda\leq10^{-6}", r"\zeta\leq10^{-8}",
            r"e_0=7\lambda+208\zeta", r"h_0=e_0+2\zeta", r"D_0=3e_0+6\zeta",
            r"E_4:=3\lambda+52\zeta+4e_0", r"R_0:=2E_4+\lambda",
            r"2D_0+3R_0=231\lambda+6564\zeta<1/32")
    # 以两组基向量分别验算系数，再取正文规定的右端点。
    for lmb, zeta in [(1, 0), (0, 1), (F(1, 10**6), F(1, 10**8))]:
        e = 7*lmb + 208*zeta
        h, d = e + 2*zeta, 3*e + 6*zeta
        r = 2*(3*lmb + 52*zeta + 4*e) + lmb
        value = 2*d + 3*r
        assert value == 231*lmb + 6564*zeta
    assert h < F(1, 2) and F(1, 2) - 4*d > 416*zeta and value < F(1, 32)
    print("0232  2D0+3R0 =", value)


def density_and_cut():
    sources(232, "sections/05-scores",
            r"f_\xi(a)=\frac{15}{16\xi}(1-a^2/\xi^2)^2\ind_{[-\xi,\xi]}(a)",
            r"\int|f_\xi'|=\frac{15}{8\xi}", r"\int_0^\xi 2b[-f_\xi'(b)]\dd b=1")
    for width in (F(1, 23), F(1, 2), F(1), F(7, 3)):
        # 升幂系数。正半轴上的导数非正，积分时利用对称性。
        coeff = [F(15, 16)*a/width**(i+1) for i, a in enumerate((1, 0, -2, 0, 1))]
        derivative = [(i+1)*a for i, a in enumerate(coeff[1:])]

        def integral(poly):
            return sum(a*width**(i+1)/(i+1) for i, a in enumerate(poly))

        assert 2*integral(coeff) == 1
        assert -2*integral(derivative) == F(15, 8)/width
        assert -2*integral([F(0)]+derivative) == 1
    sources(232, "sections/07-finite-graph", r"A_0=10^{12}", r"\tau:=10^{-4}/4",
            r"A_0\tau^2=625>22", r"T_0=100\kappa", r"T\le72\kappa\nu")
    tau = F(1, 4*10**4)
    assert (F(1, 10**4) - F(1, 10**6))/2 >= tau
    assert 10**12*tau**2 == 625 > 22 and 2*36 == 72 < 100
    print("0232  4 density scales and cut coefficients OK")


def weights():
    sources(233, "reduction", r"M=m^m+m^2|V|", r"k_v=1+\lfloor Mw_v\rfloor",
            r"\mu_v-w_v=\frac{e_v-E_0w_v}{n}",
            r"\|\mu-w\|_{\mathrm{TV}}\leq \frac{E_0}{n}",
            r"\|\mu\otimes\mu-w\otimes w\|_{\mathrm{TV}}\leq \frac{2}{m^2}")
    count = 0
    for m, size, denominator in product((2, 3, 4), range(1, 5), range(1, 11)):
        for cuts in combinations_with_replacement(range(denominator+1), size-1):
            w = [F(b-a, denominator) for a, b in pairwise((0, *cuts, denominator))]
            M = m**m + m**2*size
            k = [1 + int(M*x) for x in w]
            n = sum(k)
            mu = [F(h, n) for h in k]
            errors = [h - M*x for h, x in zip(k, w)]
            E = sum(errors)
            assert all(0 < e <= 1 for e in errors) and n == M+E
            assert all(y-x == (e-E*x)/n for x, y, e in zip(w, mu, errors))
            tv = sum(abs(y-x) for x, y in zip(w, mu))/2
            tv2 = sum(abs(y*v-x*u) for (x, y), (u, v) in
                      product(zip(w, mu), repeat=2))/2
            assert tv <= E/n <= F(size, M) <= F(1, m*m)
            assert tv2 <= 2*tv <= F(2, m*m)
            count += 1
    print("0233  multiplicity tests", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("需要启用 Python 断言")
    tag_bound()
    density_and_cut()
    weights()


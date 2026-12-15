"""第 218 篇的独立数值复核，要求 Python 3.9+，仅用标准库。

在仓库根目录运行
    python -I -B paper_updates/qa/0218/recheck.py paper_updates/original/0218/build paper_updates/translated/0218
在各个目录下复用时，可给出任意多个含 sections 的稿件根目录。
若不指定稿件目录，仅复算并对照手工抄录的数值。
本脚本检验下列有限恒等式及比较，不核实算法时间复杂度或完整数学证明。

复算依据和精度
    sections/03-motifs.tex，h=100, v=C(h,3), N=v³, m=h³, I=3v²。
    比特网络的邻居数 z=3 C(h−3,2)，复数网络 z=C(h−3,3)+3(h−3)。
    中心连线数 c 分别为 h 和 h+1，故 W=2N+I(vz+c), L=Ich。
    按 eq:rank-budget-labels 和两个接口命题，复数秩和 s=Wm−2N+2L，
    比特情形还需加 N。检查两网络的 L/N 及 η=(Wm−s)/(Wm)，
    并用 η>20/2^50 和 m<2^20 检验论文中指数比较所用的数值前提。
    sections/05-layers.tex，对复数网络计算 E=64(W+m+1)^3, B=s+E，
    ν 为满足 m^ν≥B 的最小正整数，C₁=max(20,ν+3)。
    eq:eight-packed-additions 的八个操作逐行作用于当前值，对布尔控制
    和 u、w 的四种奇偶组合检查 eq:eight-packed-result，并附带负整数样例。
    全部使用任意精度整数与精确分数，不使用浮点数或近似对数。
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import sys


def check(condition, name):
    if not condition:
        raise ValueError(name)


def verify():
    h = 100
    v = comb(h, 3)
    m, N, I = h**3, v**3, 3*v**2
    check((v, N, m, I) == (161700, 4227952113000000, 1000000, 78440670000), "v,N,m,I")
    check(m < 2**20, "m")
    print(f"v={v} N={N} m={m} I={I}")
    expressions = [r'h=100', rf'v=\binom h3={v}', rf'N=v^3={N}', rf'm=h^3={m}', rf'I=3v^2={I}']
    for k, kind, expected in (
        (1, 'b', (13968, 177176569091445000000, 177176569088785861287000000,
                  F(100,539), F(339,22587335000000))),
        (2, 'c', (147731, 1873807244643542670000, 1873807244636671267308000000,
                  F(101,539), F(73,19906842167500))),
    ):
        c = h+k-1
        z = 3*comb(h-3,2) if k == 1 else comb(h-3,3)+3*(h-3)
        W = 2*N + I*(v*z+c)
        L = I*c*h
        s = W*m-k*N+2*L
        loss, eta = F(L,N), F(W*m-s,W*m)
        check((z, W, s, loss, eta) == expected, kind)
        check(loss < F(1,2) and eta > F(20,2**50), f"recurrence {kind}")
        print(f"{kind}: z={z} c={c} W={W} L={L} s={s} L/N={loss} eta={eta}")
        expressions.extend([f"={z}", f"={W}", f"={s}"])
        expressions.extend(r"\frac{%d}{%d}" % (q.numerator,q.denominator) for q in (loss,eta))
    E = 64*(W+m+1)**3
    B = s+E
    check(24*W**3+4*s+4*W+4 < E, "arithmetic budget")
    nu = 1
    while m**nu < B:
        nu += 1
    C1 = max(20,nu+3)
    check(nu == 11 and C1 == 20 and m**10 < B < m**11, "guard parameters")
    print(f"B={B} nu={nu} C1={C1}")
    cases = 0
    for c, x, y in product(range(2), range(-2,2), range(-2,2)):
        u, w = x, y
        u -= c*(w%2 == 0)
        w -= c*(u%2 == 0)
        u += c*(w%2 == 0)
        w += c*(u%2 == 0)
        w += c*(u%2 == 1)
        u += c*(w%2 == 1)
        w -= c*(u%2 == 1)
        u -= c*(w%2 == 1)
        check((u,w) == (x+c*(1-2*(x%2)),y), f"eight-packed {c,x,y}")
        cases += 1
    print(f"eight-packed cases={cases}")
    return expressions, [f"m&={m}",f"W&={W}",f"s&={s}",rf"\nu={nu}",f"C_1={C1}"]


if __name__ == "__main__":
    targets = verify()
    for root in sys.argv[1:]:
        for stem, terms in zip(("03-motifs","05-layers"), targets):
            p = Path(root)/"sections"/(stem+".tex")
            source = "".join(p.read_text(encoding="utf8").split()).replace("{,}","")
            for term in terms:
                check("".join(term.split()) in source, f"{p}: {term}")
            print(f"{p}: checked {len(terms)} printed constants")
    print("OK")

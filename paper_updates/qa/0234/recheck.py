"""第 234–235 篇的有限复算。只用标准库，不检验一般性定理。"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]


def clean(s):
    return re.sub(r"\s+", "", s)


def check_bin_types():
    """从两个版本读出表 1，按十个方程独立枚举五件物品。"""
    roles = ["Tp Tm Srow", "Zanc Yanc", "Up Um Waux", "DM DG", "FT FM FG"]
    types = " ".join(roles).split()
    equations = (r"N_{\Tp}+N_{\Tm}-N_{\FT}&=0",
                 r"N_{\Zanc}-N_{\FT}-N_{\FM}&=0",
                 r"N_{\Up}+N_{\Um}-N_{\FT}-N_{\FM}&=0",
                 r"N_{\DM}-N_{\FT}-N_{\FM}&=0",
                 r"N_{\Tm}-N_{\Um}&=0")
    for folder in ("original/0234/build/source", "translated/0234"):
        src = (ROOT / folder / "instance.tex").read_text(encoding="utf8")
        table = src.split(r"\midrule")[1].split(r"\bottomrule")[0]
        rows = []
        for row in table.strip().split(r"\\"):
            if row.strip():
                cols = [clean(col) for col in row.split("&")]
                assert len(cols) == 6
                assert all(re.fullmatch(r"\$\\[A-Za-z]+\$", s) for s in cols[1:])
                rows.append((cols[0], tuple(s[2:-1] for s in cols[1:])))
        assert [s for s, _ in rows] == [r"$\mathrmM$"]*3 + [r"$\mathrmG$"]
        assert len({r for _, r in rows}) == 4
        listed = {r for _, r in rows}
        assert all(all(i in role.split() for i, role in zip(r, roles)) for r in listed)
        for eq in (*equations, r"5N_r-\sum_sN_s=0", r"p(i)=\sum_{j=0}^9 100^j\delta_j(i)",
                   r"H_{e,j}&=j(R+1)^{e-1}-1", r"\theta_e&=(R+1)^{e-1}-1"):
            assert clean(eq) in clean(src), eq
        results = set()
        count = 0
        for items in combinations_with_replacement(types, 5):
            count += 1
            n = Counter(items)
            d = [5*sum(n[t] for t in group.split()) - 5 for group in roles]
            d.extend((n["Tp"]+n["Tm"]-n["FT"], n["Zanc"]-n["FT"]-n["FM"],
                      n["Up"]+n["Um"]-n["FT"]-n["FM"], n["DM"]-n["FT"]-n["FM"],
                      n["Tm"]-n["Um"]))
            score = sum(a * 100**i for i, a in enumerate(d))
            assert (score == 0) == (not any(d))
            if score == 0:
                results.add(items)
        assert count == 6188 and results == listed
    # 模式配对还要落实到第 4 节的分配语句。公式序列相同也可能误置角色。
    assignment = clean((ROOT / "translated/0234/completeness.tex").read_text(encoding="utf8"))
    assert r"为每个树行配以一件$\FT$标志物品" in assignment
    assert r"再将$\FM$标志物品逐一配给这里用到的每个$\Srow$行" in assignment
    return count, len(results)


def check_order():
    """小参数只检验位置与边的次序不等式，不生成整棵树。"""
    count = 0
    for R in (1, 2, 3, 7, 13):
        for m in range(1, 8):
            theta = {e: (R + 1)**(e-1) - 1 for e in range(1, m+1)}
            H = {(e, j): j*(theta[e]+1)-1 for e in theta for j in range(1, R+1)}
            for r, h in H.items():
                e = r[0]
                assert 0 <= h < (R + 1)**m
                for other in H:
                    if other > r:
                        assert H[other] - h >= theta[e] + 1
                        count += 1
                for f in theta:
                    if f > e:
                        assert theta[f] - theta[e] >= H[e, R] + 1
                        count += 1
    return count


def check_polynomial():
    """在有理网格上逐项比较第 235 篇熵区间估计的展开式。"""
    for folder in ("original/0235/build", "translated/0235"):
        s = clean((ROOT / folder / "sections/thinning.tex").read_text(encoding="utf8"))
        for eq in (r"3(2-tu-t^2u^2)", r"2(2+tu)(1-t)-3tu^2(1-tu)",
                   r"C_2=12-8u+8u^2-6u^3", r"C_1=3u^2-u-8", r"C_3=u(3-u)(2-3u^2)",
                   r"8(C_2-u)-C_1^2", r"2(5u-3)^2+u^2(1+9u)+10"):
            assert eq in s, eq
    count = 0
    for i, j in product(range(33), repeat=2):
        u = Q(i, 32)
        t = Q(j, 32)/(1+u)
        a = 3*u**2-u-8
        b = 12-8*u+8*u**2-6*u**3
        c = u*(3-u)*(2-3*u**2)
        P = 3*(2-t*u-t**2*u**2)-(2*(2+t*u)*(1-t)-3*t*u**2*(1-t*u))*(1+t*(3-u))
        assert P == 2+a*t+b*t**2+c*t**3
        assert c+u*(1+u) == u*(1-u)*(7+6*u-3*u**2) >= 0
        assert 8*(b-u)-a**2 == 4+(1-u)*(2*(5*u-3)**2+u**2*(1+9*u)+10) >= 4
        assert 8*P >= (4+a*t)**2+4*t**2 > 0
        count += 1
    return count


def check_small_cubes():
    """十进制浮点抽查布尔特例。二分求逆。允许误差为 1e-45。"""
    for folder in ("original/0235/build", "translated/0235"):
        s = clean((ROOT / folder / "main.tex").read_text(encoding="utf8"))
        assert r"I(f(X);Y)\le\psi(|\rho|r_m)\le\psi(|\rho|)" in s
        assert r"r_m=\psi^{-1}(H(m))" in s
    count = tight = 0
    with localcontext() as ctx:
        ctx.prec = 70
        L = D(2).ln()
        eps = D("1e-45")

        @lru_cache(None)
        def H(x):
            return -sum(p*p.ln() for p in ((1+x)/2, (1-x)/2) if p)

        @lru_cache(None)
        def inverse(info):
            lo, hi = D(0), D(1)
            for _ in range(190):
                mid = (lo+hi)/2
                if L-H(mid) < info:
                    lo = mid
                else:
                    hi = mid
            return (lo+hi)/2

        for n in range(4):
            N = 1 << n
            for rho in (D("-0.75"), D("0.25"), D("0.5")):
                # X 在每个给定 Y 条件下的分布。距离为 d 的项权重相等。
                weights = [((1-rho)/2)**d*((1+rho)/2)**(n-d) for d in range(n+1)]
                K = [[weights[(x ^ y).bit_count()] for x in range(N)] for y in range(N)]
                assert all(sum(row) == 1 for row in K)
                for f in product((-1, 1), repeat=N):
                    mean = D(sum(f))/N
                    info = H(mean) - sum(H(sum(a*b for a, b in zip(f, row))) for row in K)/N
                    bound = L-H(abs(rho)*inverse(H(mean)))
                    assert -eps <= info <= bound + eps and bound <= L-H(abs(rho)) + eps
                    if any(all(f[x] == f[0]*(1-2*((x >> i) & 1)) for x in range(N))
                           for i in range(n)):
                        assert abs(info-(L-H(abs(rho)))) <= eps
                        tight += 1
                    count += 1
    assert count == 834 and tight == 36
    return count, tight


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    print("234 五物品多重集数与零主分值模式数", *check_bin_types())
    print("234 次序比较次数", check_order())
    print("235 有理网格点数", check_polynomial())
    print("235 布尔函数与噪声参数组合数，其中带符号坐标的个数", *check_small_cubes())

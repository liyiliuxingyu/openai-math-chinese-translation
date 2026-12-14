"""第 197 篇的独立算术复算，使用 Python 3.10+ 标准库。

从工作区根目录运行
    python paper_updates/qa/0197/recheck.py
在脚本目录内运行
    python recheck.py

检查 d、A、D 的指定多项式积分，缩放附录表内的八个二次系数，
以及 ε=1/2000 时主构造的精确面积和的有理包围区间及其余项界。
本文公式已手工转录。此脚本不解析 LaTeX，不检查翻译或排版，
不证明几何覆盖、渐近余项的一致性或所有参数下的数学结论。

公式依据
    sections/construction.tex 的 eq:parameters、eq:axis-coefficients、
    eq:cutoffs，以及 sections/area.tex 的 eq:exact-area-sum。
    ε=1/2000，η=1/1000，M=1/ε²，n=2M，Δ=1/M，柱体数为 2n。
    关于 q=0 对称的两个区间具有相同的求和项，只遍历正半轴上
    [l,r]=[(j-1)/M,j/M]，j=1,...,M。d(q)=(q²+q⁴)/16 在此递增。
    α=(1+lr)/4，β=(l+r)/4，T=1/2+ε²(η+d(r))。
    S/H=(2/M) Σ T²/sqrt(1+ε²(α²+2β²))，H=√2。
    按 ext:general-cost，若 τ=c·u，则 u² 的系数为
    c²·(2η+∫_{-1}^1[d(q)-A(q)/8]dq)，A(q)=(1+q²)²/16+q²/2。

精度
    逐项以整数平方根在 10^-30 网格上向下、向上包围投影因子。
    累加和比较全部使用整数或有理数。输出下界向下、上界向上舍入
    到小数点后 36 位。该位数只用于显示，不表示区间宽度为 10^-36。
"""
from fractions import Fraction as F
from math import isqrt


def require(condition, name):
    if not condition:
        raise ArithmeticError(name)


def integral(coefficients, radius=F(1)):
    """精确计算多项式在 [-radius, radius] 上的积分。"""
    return sum(
        2 * coefficient * radius ** (degree + 1) / (degree + 1)
        for degree, coefficient in coefficients.items()
        if degree % 2 == 0
    )


def check_coefficients():
    d = integral({2: F(1, 16), 4: F(1, 16)})
    a = integral({0: F(1, 16), 2: F(10, 16), 4: F(1, 16)})
    # D(Y)=Y²/4+Y⁴，见 alternative-estimates.tex 的直角坐标面积计算。
    cartesian = integral({2: F(1, 4), 4: F(1)}, F(1, 2))
    require((d, a, cartesian) == (F(1, 15), F(17, 30), F(1, 30)), "integrals")
    print(f"integrals d, A, D = {d}, {a}, {cartesian}")

    # scaling-specializations.tex 中的表，按行列出 u、c=τ/u、η、u² 的系数。
    rows = (
        ("1/n", 2, F(1, 1920), F(-1, 80)),
        ("alpha", 1, F(1, 1000), F(-13, 6000)),
        ("1/n", 1, F(1, 1000), F(-13, 6000)),
        ("c", 1, F(1, 1000), F(-13, 6000)),
        ("1/n", 2, F(1, 960), F(-1, 120)),
        ("1/n", F(1, 4), F(1, 960), F(-1, 7680)),
        ("lambda", F(1, 2), F(1, 960), F(-1, 1920)),
        ("1/n", F(1, 2), F(1, 1000), F(-13, 24000)),
    )
    for row, (variable, multiplier, eta, expected) in enumerate(rows, 1):
        coefficient = multiplier**2 * (2 * eta + d - a / 8)
        require(coefficient == expected, f"table row {row}")
        print(f"row {row}, u={variable}, coefficient of u^2 = {coefficient}")


def outward(value, upper, digits=36):
    """先对 10^digits·value 向指定方向舍入到整数，再插入小数点。"""
    scaled = value.numerator * 10**digits
    integer = -((-scaled) // value.denominator) if upper else scaled // value.denominator
    whole, part = divmod(abs(integer), 10**digits)
    return ("-" if integer < 0 else "") + f"{whole}.{part:0{digits}d}"


def check_main_example():
    epsilon = F(1, 2000)
    m = 2000**2  # 本脚本中的 M，即每族正半轴上的区间数
    require(epsilon**2 == F(1, m), "grid")
    q = 16 * m**4
    b = m * q
    require(b % 2 == 0 and q % 1000 == 0, "common denominator")
    t0 = b // 2 + q // 1000
    grid = 10**30
    numerator = b * grid**2
    m2 = m * m
    lower_sum = width_sum = 0
    for j in range(1, m + 1):
        j2 = j * j
        # a=Q(α²+2β²)，t=BT，其中 Q=16M⁴，B=MQ。
        a = (m2 + j2 - j)**2 + 2 * (2 * j - 1)**2 * m2
        t = t0 + j2 * (m2 + j2)
        # floor(sqrt(floor(x)))=floor(sqrt(x))，x 非负。
        # k/grid ≤ sqrt(B/(B+a)) < (k+1)/grid。
        k = isqrt(numerator // (b + a))
        weight = t * t
        lower_sum += weight * k
        width_sum += weight

    common = m * b**2 * grid
    lower = F(2 * lower_sum, common)
    upper = lower + F(2 * width_sum, common)
    require(0 < lower < upper < F(1, 2), "strict saving")
    approximation = F(1, 2) - F(13, 6000) * epsilon**2
    r0 = (lower - approximation) / epsilon**4
    r1 = (upper - approximation) / epsilon**4
    require(-2 <= r0 <= r1 <= 2, "remainder")
    print(f"epsilon={epsilon}, n={2*m}, cylinders={4*m}, grid=1e-30")
    print(f"{outward(lower, False)} <= S/H <= {outward(upper, True)} < 1/2")
    print(f"{outward(r0, False)} <= remainder/epsilon^4 <= {outward(r1, True)}")
    print("Arithmetic checks passed.")


if __name__ == "__main__":
    check_coefficients()
    check_main_example()

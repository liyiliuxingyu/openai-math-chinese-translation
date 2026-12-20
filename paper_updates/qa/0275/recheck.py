"""第 275 篇的局部复算。译者编写，仅检查所列恒等式的有限组算例。"""
from fractions import Fraction as Q
from itertools import product


def capped_gap():
    """式 (2.6)、(2.13)。x'=x，y'=λy，λ 表示 Λ_k。"""
    samples = [Q(i, d) for d in (1, 7, 13) for i in (1, 2, 5, 31)]
    count = 0
    for x, y, rate in product(samples, repeat=3):
        gap = x * y / (x + y)
        assert 0 < gap < min(x, y)
        assert gap * y / (y - gap) == x
        # 直接对分子和分母求导，再和文中的对数导数比较。
        dx, dy = x, rate * y
        num_prime = dx * y + x * dy
        deriv = (num_prime * (x + y) - x * y * (dx + dy)) / (x + y)**2
        ratio = x / y
        assert deriv / gap == (1 + ratio * rate) / (1 + ratio)
        assert min(1, rate) <= deriv / gap <= max(1, rate)
        count += 1
    return count


def sweep():
    """引理 2.9。检验 x = b + a u^k，u > 0 时的逆速度对数导数。"""
    count = 0
    for a, b, k, u in product((1, 3, 7), (-5, 0, 4), range(2, 8),
                              (Q(3, 2), Q(5, 2), Q(17, 3), Q(101, 7))):
        x = b + a * u**k
        if x <= 0:
            continue
        # w(x) 与 (x-b)^((1-k)/k) 成正比。
        independent = Q(1 - k, k) / (x - b)
        first = a * k * u**(k - 1)
        second = a * k * (k - 1) * u**(k - 2)
        assert independent == -second / first**2
        count += 1
    return count


def separation_scale():
    """式 (3.35) 最后的等号。z 为 Z_n，ratio 为 exp(g)，rate 为 Λ_n。"""
    count = 0
    for z, ratio, rate, delta in product((10, 100, 10000), (2, 37, 503),
                                          (Q(1, 5), Q(1), Q(117)),
                                          (Q(1, 11), Q(1), Q(101), Q(800))):
        slope = delta / rate
        weighted = ratio / delta * z * slope / (1 + slope)
        assert weighted == z * ratio / (rate + delta)
        count += 1
    return count


def right_edge():
    """按式 (3.40) 选取 B_1 后，核对右端的两个一次项系数。"""
    count = 0
    for width, offset, step in product(range(2, 16), range(1, 7), range(1, 9)):
        kappa = Q(1, width)
        c3 = kappa + (1 - kappa) * Q(offset, 7)
        threshold = (1 - kappa) / (c3 - kappa)
        assert 1 + kappa * (threshold - 1) == c3 * threshold
        b1 = threshold + Q(step, 11)
        assert 1 + kappa * (b1 - 1) < c3 * b1
        count += 1
    return count


def seam_jumps():
    """分段 Taylor 估计。逐段推进多项式的导数，与显式跳跃量之和比对。"""
    from math import factorial
    count = 0
    for n, side, depth, sign in product(range(1, 9), (-1, 1), (2, 5, 11), (-1, 1)):
        v = Q(side, depth)
        nodes = [v / 5, v / 2, 3 * v / 4]
        jets = [Q(0)] * n + [Q(sign * n, 3)]
        direct = jets[n] * v**n / factorial(n)
        bound = abs(direct)
        left = Q(0)
        for i, t in enumerate(nodes + [v]):
            jets = [sum(jets[a + h] * (t - left)**h / factorial(h)
                        for h in range(n - a + 1)) for a in range(n + 1)]
            left = t
            if t == v:
                continue
            for a in range(n):
                jump = (-1)**(i + a) * t**(n + 1 - a) / (i + 2)
                jets[a] += jump
                direct += jump * (v - t)**a / factorial(a)
                bound += abs(jump) * abs(v - t)**a / factorial(a)
        assert jets[0] == direct and abs(jets[0]) <= bound
        count += 1
    return count


def implicit_coefficients():
    """标量例 J d + B d² + w (A + C d) = 0。按次递推，再逐系数代回。"""
    count = 0
    for j, b, a, c in product((-3, 1, 2), (Q(-1, 2), Q(2)), (-2, 1), (-1, 0, 3)):
        d = [Q(0)]
        for k in range(1, 11):
            square = sum(d[h] * d[k - h] for h in range(1, k))
            d.append(-(b * square + c * d[-1] + (a if k == 1 else 0)) / j)
        residual = [j * x for x in d]
        residual[1] += a
        for u, x in enumerate(d):
            if u + 1 < len(d):
                residual[u + 1] += c * x
            for v, y in enumerate(d[:len(d) - u]):
                residual[u + v] += b * x * y
        assert not any(residual)
        count += 1
    return count


def reverse_taylor():
    """式 (5.5)。在 w 点截断，检验 A(w) = (1+aw)^p 在 0 的值与截去的第 p 次项。"""
    from math import comb
    count = 0
    for p, a, w in product(range(1, 10), (-3, 2, 4), (Q(-1, 7), Q(1, 13), Q(3, 19))):
        scaled = a * w
        value = sum(comb(p, j) * (-scaled)**j * (1 + scaled)**(p - j) for j in range(p))
        assert 1 - value == (-scaled)**p
        count += 1
    return count


def width_schur():
    """式 (5.6) 到 (5.8) 和 (5.20) 的一维低层块。先求两列全导数再消元。"""
    count = 0
    for yq, yu, rq, ru, radius, u, lw in product((-2, 3), (-1, 0, 2),
                                                   (-2, 5), (0, 3), (Q(1, 11), Q(2, 15)),
                                                   (-1, 0, 1), (-1, 2)):
        # dL = ly dY + lw dW + lr dR + direct，q 和 u 是独立输入。
        ly, lr, direct = Q(7, 3), Q(-2, 5), Q(5, 4)
        k = ru - Q(rq * yu, yq)
        for w in (-radius, radius):
            wq = w * (ly * yq + lr * rq) / (1 - w * lw)
            wu = w * (ly * yu + lr * ru + direct) / (1 - w * lw)
            assert wu - wq * yu / yq == w * (direct + lr * k) / (1 - w * lw)
        for j in (1, 2, 4):
            h = radius**j
            w = h * u
            wq = w * j * (ly * yq + lr * rq) / (1 - w * j * lw)
            wu = (h + w * j * (ly * yu + lr * ru)) / (1 - w * j * lw)
            assert wu - wq * yu / yq == h * (1 + u * j * lr * k) / (1 - w * j * lw)
        count += 1
    return count


def charge_tail():
    """式 (6.16)、(6.23) 后的高次尾部不等式。包括分量为零和非整数的截断下限。"""
    from math import ceil
    count = 0
    for m1, m2, b1, b2 in product(range(4), range(4), (1, 3, 5), (2, 5)):
        a = 2 * m1 + 3 * m2
        b_min = min(b1, b2)
        cutoff = max(1, ceil(Q(2 * a, b_min)))
        for n in (cutoff + 1, cutoff + 4, 3 * cutoff + 1):
            for n1 in (0, n // 2, n):
                n2 = n - n1
                delta = b1 * n1 + b2 * n2 - a
                assert 2 * delta >= b_min * n
                for beta, nu in ((Q(2, 5), Q(-7, 6)), (Q(-3, 4), Q(-1, 5))):
                    kappa = beta * m1 - 2 * beta * m2 + nu * n1 + 3 * nu * n2
                    assert abs(kappa / delta) <= 2 * abs(beta) / 2 + 6 * abs(nu) / b_min
                    count += 1
    return count


def primitive_operator():
    """式 (6.41)。用有限和或零常数积分求原函数，逐项求导回代。"""
    from math import factorial
    count = 0
    for degree, c, shift in product(range(10), (Q(0), Q(2), Q(-1, 3), Q(3, 5)), (1, 2, 4)):
        f = [Q((-1)**j * (j + shift), j + 1) for j in range(degree + 1)]
        y = [Q(0)] * (degree + 2)
        if c:
            for j, term in enumerate(f):
                for k in range(j + 1):
                    y[j-k] += (-1)**k * c**(-k-1) * term * factorial(j) / factorial(j-k)
            assert y[-1] == 0
        else:
            for j, term in enumerate(f):
                y[j+1] = term / (j + 1)
            assert y[0] == 0
        assert [c * y[j] + (j + 1) * y[j+1] for j in range(degree + 1)] == f
        count += 1
    return count


def layer_weight():
    """式 (7.11)。取 q 和 D 为 log 2 的整数倍，另核对平衡投影与导子的符号。"""
    count = 0
    for a, b, t in product(range(8), range(8), range(1, 11)):
        for j in range(t + 1):
            left = Q(1, 2**j)
            right = Q(1, 2**(t-j))
            p = Q(1, 2**t)
            value = left**a * right**b
            assert value == p**b * Q(2)**((b - a) * j) <= p**min(a, b)
            if a == b:
                assert value == p**a
            derivative = -a * left * left**(a - 1) * right**b
            derivative += b * left**a * right * right**(b - 1)
            assert derivative == (b - a) * value
            count += 1
    return count


def stable_conjugacy():
    """式 (7.8)–(7.10)。常系数二次场，直接核对有理变换及其前九个非线性项。"""
    count = 0
    for h, v, coefficient, c in product((Q(1, 16), Q(1, 23), Q(1, 61)),
                                        (Q(-1, 5), Q(0), Q(1, 7)), (-1, 0, 2), (-2, 1)):
        a = v / h - coefficient * v - c * v**2
        b = coefficient + 2 * c * v
        diagonal = -1 + h * b
        ratio = h * c / diagonal

        def g(y):
            return a + coefficient * y + c * y**2

        assert -v + h * g(v) == 0
        for u in (Q(-1, 4), Q(0), Q(2, 7)):
            y = v + u / (1 - ratio * u)
            derivative = 1 / (1 - ratio * u)**2
            assert diagonal * u * derivative == -y + h * g(y)
            assert (y - v) / (1 + ratio * (y - v)) == u
        series = [v] + [ratio**j for j in range(10)]
        for m in range(2, 11):
            nonlinear = c * sum(series[j] * series[m-j] for j in range(1, m))
            assert (m - 1) * diagonal * series[m] == h * nonlinear
        count += 1
    return count


def two_costs():
    """例 8.4。卷积的系数按各单项式积分，与两个分支分别比较至 L 的十二次。"""
    from math import factorial
    count = 0
    for a, b in product((Q(0), Q(1, 3), Q(2), Q(3, 2), Q(1, 11)), repeat=2):
        for m in range(1, 13):
            # ∫_0^L t^i (L-t)^j dt = i! j! L^(i+j+1)/(i+j+1)!
            integral = sum((-a)**i * (-b)**(m-1-i) for i in range(m)) / factorial(m)
            if a == b:
                formula = (-a)**(m-1) / factorial(m-1)
            else:
                formula = ((-a)**m - (-b)**m) / ((b-a) * factorial(m))
            assert integral == formula
            count += 1
    return count


def residue_jets():
    """式 (8.18) 后的乘积求导。逐次反解分母多项式，再核对弱分拆求和式。"""
    from math import factorial

    def powers(ds, q):
        if len(ds) == 1:
            return ds[0]**(-q)
        return sum(ds[0]**(-j) * powers(ds[1:], q-j) for j in range(q + 1))

    count = 0
    for size in (1, 2, 3):
        for ds in product((Q(-3, 2), Q(1, 5), Q(2)), repeat=size):
            denominator = [Q(1)]
            for d in ds:
                denominator = [d * x + y for x, y in zip(denominator + [Q(0)],
                                                          [Q(0)] + denominator)]
            coefficients = [1 / denominator[0]]
            for q in range(9):
                if q:
                    coefficients.append(-sum(denominator[j] * coefficients[q-j]
                                             for j in range(1, min(size, q) + 1)) / denominator[0])
                jet = (-1)**q * factorial(q) * powers(ds, q) / denominator[0]
                assert factorial(q) * coefficients[q] == jet
                count += 1
    return count


def euler_and_poles():
    """引理 9.2、式 (9.1) 与例 9.3。记录有限测试点数。"""
    count = 0
    for n in range(-72, 73):
        q = Q(n, 24)
        complement = abs(1 + q) > 2 * abs(q)
        assert complement == (Q(-1, 3) < q < 1)
        if complement:
            assert Q(2, 3) < 1 + q < 2
        count += 1
    for base, shift, k in product((Q(1, 3), Q(5)), (Q(1, 24), Q(1, 211)), range(-5, 7)):
        tau = base + shift
        assert shift / tau * tau**k == base**(k-1) * shift * (1 + shift/base)**(k-1)
        count += 1
    for eps, j in product((Q(1, 11), Q(1, 43), Q(1, 1001)), range(-10, 11)):
        y = 1 + Q(j, 40)
        u = eps * y
        original = 1 / (u*u + eps*eps)
        assert original / eps == eps**(-3) / (1 + y*y)
        assert original * eps**2 >= Q(16, 41)
        count += 1
    return count


def inner_box():
    """对式 (9.10) 直接代入 r=s z，按商法则求导并与式 (9.13) 比对。"""
    count = 0
    for i, s, z, h, gamma in product(range(2, 8), (Q(1, 7), Q(1, 23)), range(-3, 4),
                                      (Q(-2), Q(1, 5)), (Q(0), Q(-2, 3), Q(5, 7))):
        r = s*z
        ai = Q(-7, 3)
        d = [Q((-1)**l, l + 1) for l in range(i-1)]
        a = [ai * d[l] * s**(i-l) for l in range(i-1)] + [Q(0), ai]
        tail = 1 / (2 + r*r)
        field = sum(x*r**l for l, x in enumerate(a)) + ai*r**(i+1)*tail
        via_quotient = (s*h*field - r*gamma*s) / s**2
        via_scale = h*ai*s**(i-1) * (z**i + sum(x*z**l for l, x in enumerate(d))
                                     + s*z**(i+1)*tail) - gamma*z
        assert via_quotient == via_scale
        count += 1
    return count


def right_amplitude():
    """例 10.4。直接解 e^{-v} 的线性初值问题，与校正后的余量解比较。"""
    count = 0
    # u 和 b 分别是 e^{v_-} 和拟定的 e^{v_+}，a 是 e^S。
    for u, b, a, chi in product((Q(1, 3), Q(2), Q(5, 2)), (Q(1, 7), Q(2), Q(4)),
                                 (Q(1), Q(7, 5), Q(3)), (Q(0), Q(-1, 5), Q(1, 11))):
        inverse_end = (1/u + chi) / a - chi
        assert inverse_end > 0
        tied = b / (u*a)
        coefficient = chi*b / tied
        assert coefficient == chi*u*a
        residual = 1 / (1 - coefficient*(1 - 1/a))
        assert residual == 1 / (1 - chi*u*(a-1))
        assert u*a*residual == 1/inverse_end
        assert residual/tied == 1/(inverse_end*b)
        count += 1
    return count


def ratio_chain():
    """式 (10.46)。以双变量多项式作测试，代入后按二项式展开独立求偏导。"""
    from math import comb
    count = 0
    for q, s, m, n in product((Q(2), Q(7, 3)), (Q(0), Q(2, 7), Q(11)), range(6), range(6)):
        top = q+s
        ratio = s/q
        ds = m*s**(m-1)*ratio**n if m else 0
        dr = n*s**m*ratio**(n-1) if n else 0
        dt, dq = Q(0), Q(0)
        for j in range(m+n+1):
            term = comb(m+n, j) * (-1)**(m+n-j) * top**j * q**(m-j)
            dt += j*term/top
            dq += (m-j)*term/q
        assert dt == ds + dr/q
        assert dq == -ds - top*dr/q**2
        count += 1
    return count


def cyclic_rank():
    """式 (11.6)。用有理数直接消元，k=1 时两个系数须相加。"""
    from math import prod
    count = 0
    for k in range(1, 6):
        for h in product((Q(1, 2), Q(1), Q(2)), repeat=k):
            matrix = [[Q(0)]*k for _ in range(k)]
            for j in range(k):
                matrix[j][(j+1) % k] += 1
                matrix[j][j] -= h[j]
            rank = 0
            for c in range(k):
                pivot = next((r for r in range(rank, k) if matrix[r][c]), None)
                if pivot is None:
                    continue
                matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
                row = matrix[rank]
                for i in range(rank+1, k):
                    a = matrix[i][c]/row[c]
                    matrix[i] = [x-a*y for x, y in zip(matrix[i], row)]
                rank += 1
            assert rank == k - int(prod(h) == 1)
            count += 1
    return count


def rotation():
    """引理 11.8。检查迹恒等式、旋转项的符号及两种扰动下的总数下界。"""
    def det(a, b):
        return a[0]*b[1] - a[1]*b[0]

    def apply(m, v):
        return m[0]*v[0]+m[1]*v[1], m[2]*v[0]+m[3]*v[1]

    identities = counts = 0
    vec = list(product((-2, 0, 3), repeat=2))
    for m in product((-2, 0, 3), repeat=4):
        for a, b in product(vec, repeat=2):
            assert det(apply(m, a), b)+det(a, apply(m, b)) == (m[0]+m[3])*det(a, b)
            assert det(a, (-a[1], a[0])) == a[0]**2+a[1]**2
            identities += 1
    for odd, plus, minus in product(range(11), repeat=3):
        assert max(odd+2*plus, odd+2*minus) >= odd+plus+minus
        counts += 1
    return identities, counts


if __name__ == "__main__":
    print("带上限的对数间隙", capped_gap())
    print("实格扫掠中的逆速度", sweep())
    print("斜率与前一层精度尺度", separation_scale())
    print("右边界上的权与衰减", right_edge())
    print("分段 Taylor 估计", seam_jumps())
    print("隐式系数递推", implicit_coefficients())
    print("反向 Taylor 展开", reverse_taylor())
    print("升格和厚度代换的 Schur 补", width_schur())
    print("非平衡项的高次尾部", charge_tail())
    print("原函数算子与共振项", primitive_operator())
    print("端点层荷数与指数界", layer_weight())
    print("稳定模型的二次场共轭", stable_conjugacy())
    print("两种代价的碰撞与分离", two_costs())
    print("留数计算中的乘积喷射", residue_jets())
    print("Euler 中心、接触档与共轭极点", euler_and_poles())
    print("内盒尺度变换", inner_box())
    print("右端振幅和余量解", right_amplitude())
    print("比值项的链式法则", ratio_chain())
    print("循环横截矩阵的秩", cyclic_rank())
    print("旋转变分的行列式恒等式与符号计数", rotation())

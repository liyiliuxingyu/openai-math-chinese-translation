"""第 281 篇的有限等式复算。这里只检查局部公式，不验证整篇证明。"""
from fractions import Fraction as Q
from itertools import product


def add(*terms):
    return tuple(sum(v) for v in zip(*terms, strict=True))


def scale(a, x):
    return tuple(a*v for v in x)


def mul(x, y):
    # 截断至 T 的二次项。
    return tuple(sum(x[j]*y[i-j] for j in range(i+1)) for i in range(3))


def midpoint():
    """式 (2.7)–(2.8)。由中点方程和正弦核分别复算一、二次系数。"""
    count = 0
    for i, j, A in product(range(-6, 7), range(-5, 6), (Q(1, 3), Q(1), Q(5, 2))):
        alpha, beta = Q(i, 3), Q(j, 4)
        z = (Q(1, 2), alpha/8, beta/16)
        T, T2 = (0, 1, 0), (0, 0, 1)
        z2 = mul(z, z)
        z3, z4 = mul(z, z2), mul(z2, z2)
        # 将 phi(X+Tz)-phi(X) 除以 A*T 后与右端的一半比较。
        left = add(z, scale(alpha/2, mul(T, z2)),
                   scale((beta+alpha**2)/6, mul(T2, z3)))
        assert left == (Q(1, 2), alpha/4, (beta+alpha**2)/12)
        # sin(增量)/(A*T) 及 exp(-2(u(X+Tv)-u(X))) 的系数，
        # 略去对应的 v 幂。相乘后第 k 项的 v 次数为 k+1。
        sine = (Q(1), alpha/2, (alpha**2+beta-A**2)/6)
        expo = (Q(1), -2*alpha, 2*alpha**2-beta)
        b0, b1, b2 = mul(sine, expo)
        assert b1 == -3*alpha/2
        assert b2 == (7*alpha**2-5*beta-A**2)/6
        integral = add(scale(b0/2, z2), scale(b1/3, mul(T, z3)),
                       scale(b2/4, mul(T2, z4)))
        assert integral == (Q(1, 8), 0, (7*beta-8*alpha**2-A**2)/384)
        count += 1
    return count


def mesh():
    """二阶 Dirichlet 差分逆及网格的边界条件。"""
    count = 0
    for q in range(2, 30):
        for j in range(1, q):
            force = [int(i == j) for i in range(1, q)]
            delta = -sum(Q(q-i, q)*f for i, f in enumerate(force, 1))
            w = [Q(0), delta]
            for f in force:
                delta += f
                w.append(w[-1]+delta)
            assert w[0] == w[q] == 0
            for i, f in enumerate(force, 1):
                assert w[i+1]-2*w[i]+w[i-1] == f
                assert w[i] == -Q(min(i, j)*(q-max(i, j)), q)
            count += 1
    return count


def balance():
    """式 (2.28)、(2.32)–(2.34) 的权重与幂次，不对极限作推断。"""
    nrows = 0
    for n, k, K in product(range(-28, 29), range(-39, 40), (1, 2, 9, 16)):
        if n*n < 2*K:
            continue
        loss = Q(K, n*n)
        v = abs(n)-abs(k)-(1-loss)*abs(n-k)
        assert v <= Q(2*K, abs(n))
        if abs(k) > abs(n):
            assert v <= 0
        assert 1+abs(n) <= (1+abs(n-k))*(1+abs(k))
        nrows += 1
    r = 17
    for P, j in product((3, 9, 32), range(20)):
        width = lambda i: (1+Q(1, 2**i))/(2*P)
        err = lambda i: Q(1, P**(2*r)*2**((r+1)*i))
        assert width(j)-width(j+1) == Q(1, 2**(j+2)*P)
        cost = P**r*2**(r*j)
        assert cost*err(j) == Q(1, P**r*2**j)
        assert cost*err(j)**2/err(j+1) == Q(2**(r+1), P**r*2**j)
    return nrows, 60


def discrete_flux():
    """对有限 Dirichlet 链求和再代回，并逐列核对循环算子的恒等式。"""
    count = 0
    for q in range(2, 18):
        for l in (1, 3, -5):
            # t 只用作非零步长，不将有理步长当作圆周上的有理转角。
            t = Q(l, q)
            a = [Q(1, 4)+Q(i-q, 200) for i in range(q)]
            f = [Q((i*l+3)**2-4, q) for i in range(1, q)]
            offset = [t*t*sum(f[:j]) for j in range(q)]
            first = -sum(x/b for x, b in zip(offset, a))/sum(1/b for b in a)
            xi = [Q(0)]
            for x, b in zip(offset, a):
                xi.append(xi[-1]+(first+x)/b)
            assert xi[0] == xi[-1] == 0
            for i in range(1, q):
                assert (a[i]*(xi[i+1]-xi[i])-a[i-1]*(xi[i]-xi[i-1]))/t**2 == f[i-1]
            count += 1
        for col in range(q):
            # 取循环置换 T，使 (T x)_i=x_{i+1}，直接作用于每个基向量。
            r = [sum(Q(j, q) for j in range(q) if (i+j) % q == col) for i in range(q)]
            assert all(r[(i+1) % q]-r[i] == int(i == col)-Q(1, q) for i in range(q))
            count += 1
    return count


def newton_powers():
    """重算归纳中 d_0 与 2 的指数。"""
    count = 0
    for B, i in product((1, 2, 5, 8, 17, 32), range(22)):
        p = 4*B+4
        assert -B+Q(7, 4)*p-p == 2*B+3
        assert B*i-Q(7, 4)*p*i+p*(i+1) == p-(2*B+3)*i
        assert -B+Q(3, 4)*p == 2*B+3
        assert B*i-Q(3, 4)*p*i == -(2*B+3)*i
        count += 1
    return count



def difference_factorization():
    """式 (3.8)。在三次与五次项组成的反对称模型上比较两种线性化。"""
    count = 0
    for j, q, alpha, beta in product(range(-6, 7), (5, 7, 9, -6), (-2, 0, 3), (-1, 1)):
        y = Q(j, 10)
        t = Q(beta, q)
        U = lambda x: x+x**3/12
        Uy = lambda x: 1+x**2/4
        Uyy = y/2
        v = lambda x: x**2-x/5+1
        vy = 2*y-Q(1, 5)
        # h 是两端坐标之差，作用量为 -h^3/24-alpha*h^5/5。
        d1 = lambda h: h**2/8+alpha*h**4
        d12 = lambda h: h/4+4*alpha*h**3
        diff = lambda x: U(x)-U(y)
        s, u = y+t, y-t
        h, k = diff(s), diff(u)
        residual = d1(h)-d1(k)
        dy = d12(h)*(Uy(s)-Uy(y))-d12(k)*(Uy(u)-Uy(y))
        E = Uy(y)*residual/t**3
        Ey = (Uyy*residual+Uy(y)*dy)/t**3
        delta = lambda x: Uy(x)*v(x)
        dR = d12(h)*(delta(s)-delta(y))-d12(k)*(delta(u)-delta(y))
        direct = ((Uyy*v(y)+Uy(y)*vy)*residual+Uy(y)*dR)/t**3
        ap = d12(h)*Uy(y)*Uy(s)/t
        am = d12(-k)*Uy(u)*Uy(y)/t
        flux = (ap*(v(s)-v(y))-am*(v(y)-v(u)))/t**2
        assert direct == flux+Ey*v(y)+E*vy
        count += 1
    return count


def area_form():
    """式 (3.31) 的二次项代入 dp∧dΘ。固定 y 求导，保留角度变化项。"""
    count = 0
    for p, v, r, theta2 in product(range(-4, 5), (1, 2, 7), (2, 5, 11), (-5, 0, 2)):
        speed = Q(v, 3)
        c = r*speed**3
        py0 = p*speed
        pt1 = 2*p*theta2-r*speed**2/4
        assert py0*2*theta2-pt1*speed == c/4 > 0
        count += 1
    return count


def endpoint_chords():
    """弦长减弧长的三次项。用 g^(3/2) 乘两项，避免浮点平方根。"""
    count = 0
    for i, j, k in product(range(-4, 5), range(-5, 6), range(-3, 4)):
        v, r, third = Q(i, 3), Q(j, 2), Q(k, 4)
        g = 1+v*v
        # 对弦长，先展开根号内除去步长平方后的表达式。
        linear = v*r
        quadratic = r*r/4+v*third/3
        chord3 = g*quadratic/2-linear**2/8
        # 对弧长，展开速度并积分。
        arc3 = (g*(r*r+v*third)/2-(v*r)**2/2)/3
        assert chord3-arc3 == -r*r/24
        count += 1
    return count


def endpoint_limit():
    """点端点的缩放极限中，直接检验分部求和、齐次关系与两根的指标。"""
    count = 0
    for k, r, x, seed in product(range(2, 11), (Q(-3, 2), Q(2, 7)), (Q(1), Q(-1, 5), Q(0)), range(4)):
        f = [0]+[Q((j+seed)**2-5, j+2) for j in range(1, k)]+[0]
        u = [Q(j*j, k*k) for j in range(k+1)]
        left = right = 0
        for i in range(1, k+1):
            z, delta, sigma = u[i]-u[i-1], f[i]-f[i-1], f[i]+f[i-1]
            left += (u[i]+u[i-1])*delta
            right -= sigma*z
            value = -r*r*z**3/24-r*x*sigma*z/2+x*x*delta**2/(2*z)
            dz = -r*r*z**2/8-r*x*sigma/2-x*x*delta**2/(2*z*z)
            dx = -r*sigma*z/2+x*delta**2/z
            assert z*dz == 3*value-2*x*dx
            assert (r*z/2+x*delta/z)**2 == -2*dz-2*r*x*f[i-1]
            assert (r*z/2-x*delta/z)**2 == -2*dz-2*r*x*f[i]
        assert left == right
        count += 1
    return count


def angles_and_disks():
    """曲率归一化恒等式、剪切后的指标和二次圆盘边界的分区。"""
    for a, b in product(range(1, 9), range(1, 9)):
        c, dphi = Q(a, b), Q(b, 3)
        square = c**2/dphi**4
        determinant = c**2/dphi**3
        assert determinant**4 / square**3 == c*c
    for n in range(64):
        index = 1-2*n
        shear_index = index+2*n
        assert shear_index == 1
        assert -shear_index-2*n == 1-2*(n+1)
    for j in range(-40, 41):
        t = Q(j, 9)
        co, si = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        assert co*co+si*si == 1
        if abs(si) < Q(1, 2):
            assert co*co-si*si >= Q(1, 2)
        else:
            assert abs(si) > Q(1, 3)
    return 64, 64, 81


def pole_runs():
    """有理剖面中连续各极点的阶、分歧指标及 n=1 时的平移式。"""
    from math import gcd

    for n, length in product(range(4, 93), range(9)):
        d = gcd(n+3, n-3)
        alpha, gamma = (n+3)//d, (n-3)//d
        m = alpha-gamma
        p = [alpha**(length-j)*gamma**j for j in range(length+1)]
        assert gcd(alpha, gamma) == 1 and m*d == 6
        assert all(alpha*b == gamma*a for a, b in zip(p, p[1:]))
        assert alpha*p[0] == m*sum(p)+gamma*p[-1]
        if m >= 2:
            assert alpha*p[0]-1 >= 2*sum(p)
        elif gamma >= 2:
            assert p[-1] % gamma**length == 0
            assert alpha*p[0]-1 + sum(x-1 for x in p) >= 2*sum(p)
        else:
            assert alpha == 2 and alpha*p[0] > sum(p)
    for j in range(-32, 33):
        w = Q(2*j+1, 4)
        R = [s*(s+1) for s in (w, w+1, w+2)]
        a, b = R[1]/R[0], R[2]/R[1]
        assert (1+b)*(1+1/a) == 4
        assert 2/(b-1) == 2/(a-1)+1 == w+1
    return 89*9, 65


def ellipse_support():
    """用有理单位向量及正定矩阵复算支撑函数的曲率半径。"""
    count = 0
    for a, b, c, j in product(range(1, 5), range(-2, 3), range(1, 5), range(-8, 9)):
        det = a*c-b*b
        if det <= 0:
            continue
        t = Q(j, 4)
        x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        q = a*x*x+2*b*x*y+c*y*y
        dq = 2*((c-a)*x*y + b*(x*x-y*y))
        ddq = 2*(a+c)-4*q
        assert q > 0
        assert q*ddq/2-dq*dq/4+q*q == det
        count += 1
    return count


def shape_fifth():
    """从 a'=ifa 及 g f²=1 生成导数，独立计算弦长展开的五次项。"""
    from math import comb

    count = 0
    for a, b, c, d in product((1, 2, 5), range(-4, 5), range(-2, 3), (-2, 0, 3)):
        f = [Q(a, 3), Q(b, 2), Q(c, 3), Q(d, 5), Q(7, 4)]
        def deriv(u, v, n):
            return sum(comb(n, j)*u[j]*v[n-j] for j in range(n+1))
        f2 = [deriv(f, f, n) for n in range(5)]
        re, im, g = [Q(1)], [Q(0)], [1/f2[0]]
        for n in range(4):
            re.append(-deriv(f, im, n))
            im.append(deriv(f, re, n))
            g.append(-deriv(f2, g+[0], n+1)/f2[0])
        # 两个中点积分互为共轭，取乘积平方根的正首项。
        X, Y = deriv(g, re, 2)/24, deriv(g, im, 2)/24
        norm4 = X*X+Y*Y+2*g[0]*deriv(g, re, 4)/1920
        assert g[2]/24-X == Q(1, 24)
        d5 = g[4]/1920-(norm4-X*X)/(2*g[0])
        assert 1920*d5 == -(f2[0]+8*f[2]/f[0])
        assert -16*d5 == (f2[0]+8*f[2]/f[0])/120
        count += 1
    return count


def kernel_potentials():
    """核方程中虚部的符号及两个实部系数。复数用实部、虚部表示。"""
    count = 0
    for i, j, k, sign in product(range(-3, 4), range(-4, 5), range(-2, 3), (-1, 1)):
        f, df, q = Q(i, 2), Q(j, 3), Q(k, 5)
        # g = F exp(i h)，h' = -sign F/2。去掉共同指数后求二阶导数。
        dh, ddh = -sign*f/2, -sign*df/2
        ddg = (q*f-f*dh**2, 2*df*dh+f*ddh)
        assert ddg == (f*(q-f*f/4), -sign*3*df*f/2)
        count += 1
    return count


def frozen_actions():
    """由微分方程生成正弦与双曲正切级数，核对两个冻结作用量及其能量。"""
    sn, th = [Q(0), Q(1)], [Q(0), Q(1)]
    for n in range(2, 10):
        sn.append(-sn[n-2]/(n*(n-1)))
        th.append(-sum(th[j]*th[n-1-j] for j in range(n))/n)
    count = 0
    for series, a, b in ((sn, 2, 1920), (th, 1, 240)):
        # 分母 λ³ 约去前，取 λ^n J^n 的系数。
        for n in range(1, 8):
            p = -a*series[n]/2**n + (Q(a, 2) if n == 1 else 0)
            E = a*(1-n)*series[n]/2**n
            assert E == (n-1)*p
            if n < 7:
                assert p == {3: Q(1, 24), 5: -Q(1, b)}.get(n, 0)
                assert E == {3: Q(1, 12), 5: -Q(4, b)}.get(n, 0)
            if n == 3:
                assert n*E == Q(1, 4)
            count += 1
    return count


def cone_disks():
    """平静剖面的二次圆盘边界上，较近碰撞点的深度与水平位移。"""
    count = 0
    for j in range(-72, 73):
        t = Q(j, 11)
        x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        sign = 1 if y >= 0 else -1
        for step in (Q(1, 2), Q(3, 2)):
            depth = (x*x-y*y)/4 + step*sign*y
            horizontal = x*y/2 - step*sign*x
            assert depth >= Q(1, 4)
            assert abs(horizontal) < 50*depth
            count += 1
    return count


def profile_series():
    """引理 7.4。只比较 x=v² 的前 13 项，不推断收敛半径或解析延拓。"""
    from math import factorial

    def times(a, b):
        return [sum(a[j]*b[n-j] for j in range(n+1)) for n in range(len(a))]

    def cube(a):
        return times(times(a, a), a)

    N = 12
    a = [Q(3, (2*j+1)*(2*j+3)) for j in range(N+1)]
    b = [0]
    for n in range(1, N+1):
        b.append(a[n]-sum(b[j]*a[n-j] for j in range(1, n)))
        assert 0 <= b[n] <= a[n]
        if n > 1:
            assert b[n] >= b[n-1]*(a[n]/a[n-1]-a[1])
    assert times(a, [Q(1)]+[-t for t in b[1:]]) == [1]+[0]*N
    for trig in (True, False):
        one = [Q(1)]+[Q(0)]*N
        sn = [Q((-1)**j, factorial(2*j+1)) for j in range(N+1)]
        g = a
        if trig:
            # sin v - v cos v 的 v^(2j+3) 系数。
            g = [3*(-1)**(j+1)*(Q(1, factorial(2*j+3))-Q(1, factorial(2*j+2)))
                 for j in range(N+1)]
        assert g[0] == 1
        for j, v in enumerate(g):
            assert (1+Q(2*j, 3))*v == (sn[j] if trig else Q(1, 2*j+1))
        # 比较 P³ (sin v / v)³ 与 g²，双曲情形去掉正弦因子。
        mult = cube(sn) if trig else one
        p = one.copy()
        for n in range(1, N+1):
            p[n] = (times(g, g)[n]-times(cube(p), mult)[n])/3
            assert p[n] >= 0
        assert times(cube(p), mult) == times(g, g)
        assert p[1] == (Q(1, 10) if trig else Q(2, 15))
        # 令 v(w)=w H(w²)/2，由 wv'=vP(v) 逐项确定 H。
        h = one.copy()
        for n in range(1, N+1):
            h2 = times(h, h)
            power = h.copy()
            total = Q(0)
            for j in range(1, n+1):
                power = times(power, h2)
                total += power[n-j]*p[j]/4**j
            h[n] = total/(2*n)
            assert h[n] >= 0
        assert h[1] == p[1]/8 > 0
    return N, 2*(N+1), 2*(N+1)


def bootstrap_exponents():
    """单侧估计的两项相同幂次、集中估计的尾指数和角度预算的幂次。"""
    count = 0
    for i, j in product(range(1, 25), range(15)):
        a, beta = Q(i, 5), Q(j, 30)
        gamma = 1/(1+a)
        e = -4/(4-gamma)
        m = 4*(2-gamma)/(4-gamma)
        assert e+1 < 0
        assert e*(gamma-2) == 2*e+4 == m < 2
        p = 2/m
        theta = 1-1/p
        zeta = min((1-2*beta)/2, theta/2)
        assert p > 1 and 0 < zeta < 1
        # 取 R 为 sigma^(-1/2) 的常数倍。
        assert -(2*beta-1)/2 >= zeta and (1-Q(1, 2))*theta >= zeta
        eta = zeta/(1-zeta)
        assert 1 < 1+eta/2 < 1/(1-zeta)
        count += 1
    for i, j in product(range(1, 16), range(1, 16)):
        alpha, eps1 = Q(i, 32), Q(j, 16)
        eps = min(1-2*alpha, eps1)/2
        assert eps > 0 and max(1+2*alpha, 2-eps1) < 2-eps
    return count, 225


def ancestor_kernel():
    """将周期长度统一缩放到一，检验平移可比性所用的逐点不等式。"""
    def dist(t):
        return min(t % 1, (-t) % 1)
    count = 0
    for n, j, i in product((5, 11, 16, 32), range(-33, 34), range(-6, 7)):
        d, u = Q(1, n), Q(j, 41)
        h = i*d/2
        assert abs(h) <= 3*d and dist(u+h) <= dist(u)+abs(h)
        a = d*d+dist(u+h)**2
        b = d*d+dist(u)**2
        assert a <= 19*b and b <= 19*a
        count += 1
    return count


def biased_moments():
    """第 9.2 小节。只对正抽样密度的有限循环模型校验归一化与平移。"""
    count = 0
    for n in range(2, 14):
        row = [Q((i-2)**2+abs(3*i-5), 7) for i in range(n)]
        m02 = sum(row)/n
        h = [v/m02 for v in row]
        assert sum(h) == n and min(h) > 0
        for level, s in product(range(1, 6), range(n)):
            target = [Q((i-level)**2+abs(i+level), level) for i in range(n)]
            # 第一场的平方与第二场的模都除以 m_x²。
            avg = sum(h[i]*target[(i+s) % n]/(m02*h[i]) for i in range(n))/n
            assert avg == sum(target)/(n*m02)
            count += 1
    return count


def limiting_energy():
    """逐项对照 J³g(wJ/2) 的 J 导数与二次项，另查单零点处的 Laurent 主部。"""
    from math import factorial
    for k in range(15):
        # g(z)=3(sin z-z cos z)/z³。
        gk = 3*(-1)**(k+1)*(Q(1, factorial(2*k+3))-Q(1, factorial(2*k+2)))
        assert (3+2*k)*gk == 3*Q((-1)**k, factorial(2*k+1))
        if k == 1:
            assert gk == -Q(1, 10)
            for m in range(-30, 31):
                f = Q(m, 7)
                da = f*f/120
                assert 3*da+gk*(f/2)**2 == 0
    for i, j in product(range(-15, 16), range(-8, 9)):
        if not i:
            continue
        a, b = Q(i, 5), Q(j, 3)
        # F=a t + b t³ + …，F⁻² 的 t⁻¹ 系数为零。
        f2 = (a*a, 0, 2*a*b)
        inv2 = (1/a**2, 0, -2*b/a**3)
        assert [sum(f2[k]*inv2[n-k] for k in range(n+1)) for n in range(3)] == [1, 0, 0]
        assert a*(-inv2[0]) == -1/a
    return 15, 61, 510


def grid_contacts():
    """第 9.7 小节。好格只能共边，坏格也可共角。穷举小矩形的染色。"""
    def crossing(w, h, colors, good):
        choices = [i for i in range(w*h) if bool(colors & (1 << i)) == good]
        def coord(i):
            return i % w if good else i // w
        reachable = {i for i in choices if coord(i) == 0}
        todo = list(reachable)
        while todo:
            i = todo.pop()
            if coord(i) == (w if good else h)-1:
                return True
            for j in choices:
                if j in reachable:
                    continue
                x, y = abs(i % w-j % w), abs(i // w-j // w)
                if (x+y if good else max(x, y)) == 1:
                    reachable.add(j)
                    todo.append(j)
        return False

    count = 0
    for w, h in ((1, 1), (1, 4), (4, 1), (2, 2), (3, 3), (3, 4), (4, 3)):
        for colors in range(1 << (w*h)):
            assert crossing(w, h, colors, True) != crossing(w, h, colors, False)
            count += 1
    return count


def odd_cycles():
    """只以有限组正权重检验奇圈上的代数式，不从这些数据构造台球桌。"""
    from math import prod

    def det(matrix):
        a = [row[:] for row in matrix]
        value = Q(1)
        for i in range(len(a)):
            pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
            if pivot is None:
                return Q(0)
            if pivot != i:
                a[i], a[pivot] = a[pivot], a[i]
                value = -value
            value *= a[i][i]
            for j in range(i+1, len(a)):
                if a[j][i]:
                    r = a[j][i]/a[i][i]
                    for k in range(i+1, len(a)):
                        a[j][k] -= a[i][k]*r
        return value

    cycles = minors = matrices = 0
    for n, seed in product((3, 5, 7), (1, 3)):
        ell = [Q(i+seed, 1+i*i+seed) for i in range(n)]
        w = [Q(2*i+seed+1, 1+(i+seed) % n) for i in range(n)]
        gamma = [w[i]*w[(i+1) % n]/ell[i] for i in range(n)]
        area = n/sum(1/g for g in gamma)
        # 以 v_0=0 起算，核对两相邻端点的行列式与一周后 v 的增量。
        v = [Q(0)]
        for i in range(n):
            j = (i+1) % n
            v.append(w[j]*(v[-1]/w[i]+area/gamma[i]))
            assert (w[i]*v[i+1]-v[i]*w[j])/ell[i] == area
        assert v[n] == n*w[0]
        m = [[Q(0)]*n for _ in range(n)]
        for i in range(n):
            for j, k in product((i, (i+1) % n), repeat=2):
                m[j][k] += 1/ell[i]
        assert det(m) == 4/prod(ell)
        curvature = [sum(x*y for x, y in zip(row, w))/w[i] for i, row in enumerate(m)]
        h = [row[:] for row in m]
        for i in range(n):
            h[i][i] -= curvature[i]
            assert sum(x*y for x, y in zip(h[i], w)) == 0
            assert h[i][i]*w[i]**2 == -gamma[i-1]-gamma[i]
            assert h[i][(i+1) % n]*w[i]*w[(i+1) % n] == gamma[i]
        assert det(h) == 0
        for i in range(n):
            keep = [k for k in range(n) if k != i]
            cofactor = det([[h[j][k] for k in keep] for j in keep])
            assert (-1)**(n-1)*area/n*prod(ell)*cofactor == w[i]**2
            minors += 1
        # 三种选择分别编码删除、实际曲率和曲率置零。
        for state in product((0, 1, 2), repeat=n):
            if all(s == 1 for s in state):
                continue
            keep = [i for i, s in enumerate(state) if s]
            b = [[(h if state[i] == 1 else m)[i][j] for j in keep] for i in keep]
            assert (-1)**state.count(1)*det(b) > 0
            matrices += 1
        cycles += 1
    return cycles, minors, matrices


def stopped_powers():
    """关于初始幂次、空隙指数和改进幅度的有理数样本。"""
    count = 0
    for i, n in product(range(1, 25), (3, 5, 7, 19)):
        rho = Q(i, 25)
        rho1 = (rho+1)/2
        gamma = (3+rho1)/4
        eps1 = (1-rho1)/4
        assert rho < rho1 < gamma < 1 and 1+rho1+eps1-gamma < gamma
        sigma = (1+gamma)/2
        for _ in range(4):
            eps = (1-sigma)/4
            assert sigma*(sigma+eps) < (sigma+sigma**2)/2 < sigma < sigma+eps < 1
            eta = eps/(4*(n+1))
            for j in range(n+1):
                xi = sigma+eps/3+(2*j+1)*eta
                assert sigma+eps/3 < xi < xi+eta/4 < xi+eta/2 < xi+eta < sigma+eps
                count += 1
            sigma = (sigma+sigma**2)/2
    return count


def tanaka_samples():
    """只抽查离散 Tanaka 使用的凸余项。用有理上下界包住平方根。"""
    from math import isqrt

    def root(a):
        den = 10**12
        m = isqrt(a.numerator*den**2//a.denominator)
        lo, hi = Q(m, den), Q(m+1, den)
        assert lo*lo <= a < hi*hi
        return lo, hi

    count = 0
    for h, i, j in product([Q(1, 2), Q(1), Q(7, 3)], range(-8, 9), range(-32, 33)):
        x, y = h*i/8, h*j/8
        if x == y:
            continue
        # 余项化为 sqrt(h²+y²) - (h²+xy)/sqrt(h²+x²)。
        a, b = root(h*h+x*x)
        c, _ = root(h*h+y*y)
        t = h*h+x*y
        lower = c-t/(a if t >= 0 else b)
        assert lower >= Q(1, 24)/h*min((y-x)**2, h*h)
        count += 1
    return count


def sign_scales():
    """核对占用量、零点圆盘与末次首次击中所用的幂次。"""
    alpha = Q(1, 100)
    h0, R, V = 6*alpha, Q(1, 2)+10*alpha, 1+2*alpha
    assert h0+max(h0, R, V/2) == Q(1, 2)+16*alpha < 1
    assert 1+2*h0+V-2*R == 1-6*alpha < 1
    assert 4*alpha-h0 < 0 and 1+6*alpha < Q(11, 10)
    # 除 d 外，以下指数均以 h1 为单位。
    robust, excluded = -Q(1, 4), -Q(1, 10)
    assert robust-excluded == -Q(3, 20) and 2*excluded == -Q(1, 5)
    assert -2-2*robust == -Q(3, 2)
    u0, h2, h1 = alpha/8, alpha/4, alpha/2
    assert 0 < u0 < Q(3, 2)*u0 < h2 == 2*u0 < h1 < 1
    count = 0
    for n in (3, 5, 7, 9, 15, 19):
        m = 10*n+1
        assert Q(n, m) < Q(1, 10)
        powers = [Q(1, 2)*Q(alpha/16)**j for j in reversed(range(m))]
        for a, b in zip(powers, powers[1:]):
            assert 0 < a < b*alpha/8 < b < 1
            count += 1
    return count


if __name__ == "__main__":
    print("中点、正弦核与驻值作用量系数", midpoint())
    print("Dirichlet 差分逆", mesh())
    print("频率权重及归纳指数", balance())
    print("离散通量与循环投影", discrete_flux())
    print("线性化与自动因式分解", difference_factorization())
    print("Newton 归纳指数", newton_powers())
    print("拉回面积形式的一次项", area_form())
    print("弦长减弧长的三次项", endpoint_chords())
    print("临界长度、端点与平方根", endpoint_limit())
    print("曲率归一化、剪切与二次圆盘", angles_and_disks())
    print("极点段与平移式", pole_runs())
    print("椭圆支撑函数", ellipse_support())
    print("形状作用量的五次项", shape_fifth())
    print("快场的核方程", kernel_potentials())
    print("冻结作用量与能量系数", frozen_actions())
    print("平静剖面的圆盘边界", cone_disks())
    print("倒数、模型 P 与逆函数级数", profile_series())
    print("自举、尾指数及角度预算", bootstrap_exponents())
    print("祖先核的平移估计", ancestor_kernel())
    print("带权抽样与水平平移", biased_moments())
    print("能量导数、二次项及单零点主部", limiting_energy())
    print("共边与共角的网格穿越", grid_contacts())
    print("奇圈、余子式与修正矩阵", odd_cycles())
    print("停止几何的指数空隙", stopped_powers())
    print("离散 Tanaka 凸余项", tanaka_samples())
    print("符号检验及候选指数间距", sign_scales())

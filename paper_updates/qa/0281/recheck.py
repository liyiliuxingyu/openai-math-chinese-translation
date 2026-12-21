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


if __name__ == "__main__":
    print("中点、正弦核与驻值作用量系数", midpoint())
    print("Dirichlet 差分逆", mesh())
    print("频率权重及归纳指数", balance())

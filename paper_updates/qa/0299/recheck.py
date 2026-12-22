"""第 299 篇的有限复算。检验特定计算和实例，不验证一般定理。"""
from fractions import Fraction as F
from itertools import product


def hexagons():
    """第 1 节。用基 1, ω 表示三角格，满足 ω² = -ω - 1。"""
    def mul(p, q):
        a, b = p
        x, y = q
        return a*x - b*y, b*x + (a-b)*y

    def norm(p):
        a, b = p
        return a*a - a*b + b*b

    def color(p):
        a, b = p
        return (a + 2*b) % 7

    u = (2, -1)
    v = mul(u, (0, 1))
    assert v == (1, 3) and u[0]*v[1] - u[1]*v[0] == norm(u) == 7
    assert color(u) == color(v) == 0
    assert {color((i, 0)) for i in range(7)} == set(range(7))
    # N(a,b) ≡ (a+2b)(a+4b) (mod 7)，可逐一核查所有剩余类。
    for a, b in product(range(7), repeat=2):
        assert (norm((a,b)) - color((a,b))*(a+4*b)) % 7 == 0
    # 4N = (2a-b)^2 + 3b^2 = (2b-a)^2 + 3a^2。若 N≤7，两坐标绝对值均小于 4。
    same = [norm(p) for p in product(range(-3, 4), repeat=2)
            if p != (0, 0) and color(p) == 0]
    assert min(same) == 7
    r = F(2, 5)
    assert 2*r < 1 and 21*r*r > (1+2*r)**2
    print("七个陪集、49 组剩余类及同色六边形的距离界通过。")


def collisions():
    """第 2 节。用精确分数检查逼近、匹配及去掉对角线的常数。"""
    # 圆弧上界。两次一致逼近误差与非常数项误差，第一项和末项取严格界。
    assert F(1,16) + 2*F(1,64) + F(1,32) == F(1,8) < F(1,4)
    # 2γ²/τ² < 10^(-4)。坏纤维概率上界严格小于下列数。
    assert F(1,10000) / F(1,10) == F(1,1000) < F(1,100)
    mismatch = 2*(3*F(1,100))**2
    assert mismatch == F(18,10000) and 1-mismatch > F(95,100)
    # |J| > 10m²。乘以 m² 后，去对角线的损失小于 1/10。
    assert F(95,100)**2 - F(1,10) == F(321,400) > F(1,4)
    # 枚举三个相位乘积盒子的小规模分配，另有不匹配的指标。
    checks = 0
    for r in range(1, 5):
        size = r*r
        for bins in product(range(5), repeat=min(size, 3)):
            total = 10*size+1
            if sum(bins) > total:
                continue
            q = F(sum(bins), total)
            distinct = sum(v*(v-1) for v in bins)
            assert F(distinct, total**2) >= q*q/size - F(1,total)
            checks += 1
    print("碰撞估计中的常数与", checks, "组有限计数通过。")


def radial():
    """第 3 节。只验等模恒等式和有上限时的余数计算，不模拟遍历极限。"""
    directions = {(-1, 0)}
    for t in {F(a,b) for a in range(-5,6) for b in range(1,6)}:
        directions.add(((1-t*t)/(1+t*t), 2*t/(1+t*t)))
    identities = 0
    for a,b in product(range(1,8), repeat=2):
        A, B, L = a*a, b*b, a*b
        for x,y in directions:
            assert x*x + y*y == 1
            re, im = x*x - y*y, 2*x*y
            left = (A-B*re)**2 + (B*im)**2
            right = ((A-B)*x+L*(re-1))**2 + ((A-B)*y+L*im)**2
            assert left == (A-B)**2 + 4*A*B*y*y == right
            identities += 1
    updates = 0
    # 样本的代价函数在 0,...,p 上按差分不等式取闭包。余数逐步累加。
    for p in range(1, 22):
        for t in range(p+1):
            costs = [float('inf')]*(p+1)
            costs[p] = costs[t] = 1
            costs[0] = 0
            while True:
                old = costs[:]
                for a,b in product(range(p+1), repeat=2):
                    costs[abs(a-b)] = min(costs[abs(a-b)], old[a]+old[b])
                if costs == old:
                    break
            for a in range(p):
                if costs[a] == float('inf'):
                    continue
                for step in (0,p,-p,t,-t):
                    b = step % p
                    assert costs[b] <= 2
                    z = (a+b) % p
                    if a+b < p:
                        assert z == p-((p-a)-b)
                        assert costs[z] <= 2*costs[p]+costs[a]+costs[b]
                    elif a+b > p:
                        assert z == a-(p-b)
                        assert costs[z] <= costs[a]+costs[p]+costs[b]
                    else:
                        assert costs[z] == 0
                    assert costs[z] <= costs[a]+4
                    updates += 1
    print("等模恒等式", identities, "例及带符号余数更新", updates, "步通过。")


if __name__ == "__main__":
    hexagons()
    collisions()
    radial()


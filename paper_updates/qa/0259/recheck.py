"""0259 的独立小例。只核对特定有限模型，不能代替一般性证明。"""
from itertools import product
from math import factorial, prod


def corrections(length):
    # V=F_2，M={0,1} 按普通乘法作用。固定一张表后检验所有状态与元组。
    tuples = list(product(range(2), repeat=length))
    successes = 0
    failures = {(v, d): 0 for v in range(2) for d in tuples}
    for values in product(range(2), repeat=len(tuples)):
        beta = dict(zip(tuples, values))
        ok = True
        for v, d in failures:
            def output(u):
                return (v*prod(u) + beta[u]) % 2
            if not any(output(d) == output(d[:j]+(1-d[j],)+d[j+1:]) for j in range(length)):
                failures[v, d] += 1
                ok = False
        successes += ok
    # 以计数等式检验 p_l = (1-2^(1-2))^l。
    assert set(failures.values()) == {2**(len(tuples) - length)}
    return successes


def lift():
    # U_1 的四个基向量由 (v,c) 编号，向量用四个系数位表示。
    def basis(v, c):
        return 1 << (2*v+c)

    def episode(prefix, suffix, correction):
        def phi(c, v):
            return (v*c*suffix + correction) % 2

        def linear(x):
            result = 0
            for v, c in product(range(2), repeat=2):
                if x & basis(v, c):
                    result ^= basis(phi(c*prefix, v), 1)
            return result

        return linear, tuple(phi(prefix, v) for v in range(2))

    maps = [episode(*params) for params in product(range(2), repeat=3)]
    cases = 0
    for (first, f), (last, g) in product(maps, repeat=2):
        for a, b in product(range(16), repeat=2):
            def affine(x):
                return last(first(x) ^ a) ^ b
            for v in range(2):
                actual = affine(basis(v, 1)) ^ affine(0)
                assert actual == basis(g[f[v]], 1)
                cases += 1
    return cases


def phase():
    # 第 4.5、4.6 节。令 m=4，列举一整周期的相位与中心的相对位置。
    n = factorial(4)
    cases = 0
    for d in range(1, 31):
        rest = d
        for p in (2, 3):
            while rest % p == 0:
                rest //= p
        sigma = d//rest
        period = n*d
        # x=0 由整体平移得到。直接筛出两个同余类的公共解。
        for z in range(period):
            y = z - z % sigma
            choices = [b for b in range(z, z+period) if b % d == 0 and (b-y) % (sigma*n) == 0]
            assert len(choices) == 1
            b, = choices
            for h in (-sigma*n, sigma*n, 1, -1):
                shifted = z+h
                y2 = shifted - shifted % sigma
                if h % (sigma*n) and y2 != y:
                    continue
                b2 = next(b0 for b0 in range(shifted, shifted+period)
                          if b0 % d == 0 and (b0-y2) % (sigma*n) == 0)
                assert (b2-b) % period == 0
                cases += 1
    return cases


def ordered_products():
    # 两点集的四个全变换，按阅读次序相乘，保留左右乘积的顺序。
    maps = list(product(range(2), repeat=2))

    def mul(a, b):
        return tuple(b[i] for i in a)

    def power(a, k):
        result = (0, 1)
        for _ in range(k):
            result = mul(result, a)
        return result

    assert any(mul(x, y) != mul(y, x) for x in maps for y in maps)
    m = len(maps)
    cases = 0
    for a, c, k in product(maps, maps, range(1, 4)):
        short = power(c, m)
        long = power(c, m+k*factorial(m))
        assert mul(a, short) == mul(a, long)
        assert mul(short, a) == mul(long, a)
        cases += 2
    return cases


if __name__ == "__main__":
    counts = [corrections(i) for i in (1, 2, 3)]
    assert counts == [0, 0, 72]
    lifts, shifts, products = lift(), phase(), ordered_products()
    assert (lifts, shifts, products) == (32768, 33792, 96)
    print("tables", counts, "lifts", lifts, "phases", shifts, "products", products)

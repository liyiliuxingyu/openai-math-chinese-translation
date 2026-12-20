"""第 271 篇的有限复核。离散模型检查信息量恒等式的代数，另查若干维数和端点。"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod


def marginal(law, names):
    counts = Counter()
    for record, mass in law:
        counts[tuple(record[name] for name in names)] += mass
    return counts


def scale(counts):
    return prod(v**v for v in counts.values())


def entropy(law, x, z):
    """总权重为 D。返回 exp(D H(X|Z))，从整数频数直接构造有理数。"""
    return Q(scale(marginal(law, z)), scale(marginal(law, z + x)))


def information(law, x, y, z):
    return entropy(law, x, z) / entropy(law, x, z + y)


def trial(index):
    # S、实际行、独立行均为四维坐标向量。另用一个四值变量随机化消息。
    # 对齐试验用实际行生成 W，独立试验用独立副本生成 W。
    rows = range(4)
    aligned, fresh = [], []
    for s, a, c, noise in product(rows, repeat=4):
        for row in rows:
            threshold = ((s + 1) * (row + 1) + index * row + (index // 4) * s) % 5
            w = int(noise < threshold)
            item = dict(S=s, G=(a, c), Y=(a == s, c == s), W=w, E=(s + w) % 2)
            fresh.append((item, 1))
            if a == row:
                aligned.append((item, 4))

    for names in ("", "SW", "SG", "SWE", "GY"):
        assert marginal(aligned, names) == marginal(fresh, names)
    assert marginal(fresh, "")[()] == 1024
    assert information(fresh, "S", "G", "W") == 1

    def gap(state):
        return (information(fresh, "S", state, "GY")
                / information(aligned, "S", state, "GY"))

    cost = information(aligned, "S", "G", "W")
    h0 = entropy(fresh, "Y", "GW")
    h1 = entropy(aligned, "Y", "GW")
    assert cost >= 1
    assert gap("W") == h0 / h1 / cost
    assert gap("W") <= gap("WE") * entropy(aligned, "E", "W")
    for law in (fresh, aligned):
        assert (information(law, "S", "WE", "GY")
                == information(law, "S", "W", "GY") * entropy(law, "E", "WGY"))

    # 独立试验的参照条件概率在实际试验下求对数期望，仍用指数形式。
    numer = marginal(fresh, "GWY")
    denom = marginal(fresh, "GW")
    likelihood = prod(Q(numer[key], denom[key[:2]])**mass
                      for key, mass in marginal(aligned, "GWY").items())
    assert gap("W") <= h0 * likelihood
    assert 1 <= 1 / (h1 * likelihood) <= cost
    return cost > 1, gap("W") < h0 * likelihood


def dimensions(d):
    surface = d - 1
    # 第 4 节与第 5 节的两组行数。
    m = k = d // 10
    ell = d // 2
    assert m > 0 and ell < surface and min(ell, surface) - k - m >= 1
    m, k, q = d // 4, d // 32, d // 16
    assert m < surface and m - k - (q - 1) >= 1 and min(k, q) > 0
    k, n = d // 2, d // 8
    assert 3 * (surface - k) >= d and min(k, surface) - 2 * n >= 1

    # 第 6 节中 r 的最小值在 k=k0, i=h0-1 处达到。
    k0, k1, h0, q = (d + 3) // 4, d // 2, d // 8, d // 32
    r = k0 - h0
    assert 8 * r >= d and 1 <= q and 2 * q <= r and r - q >= 2
    assert 4 * (k1 + 1 + h0) <= 3 * d
    # 第 7 节的混合分布取矩阶数与奇点处的可积指数。
    n = ell = d // 10
    k = d // 3
    assert ell >= 2 and 10 * (k - ell - n) >= d and 2 * (surface - k) >= d

    # 第 8 节中四个 Markov 上界，最后一列是留下的成功概率下界。
    for count, rho, p, eta, remain in (
        (d // 4, Q(1, 2), Q(2, 3), Q(1, 3), Q(1, 3)),
        (d // 2, Q(1, 4), Q(2, 3), Q(8, 15), Q(2, 15)),
        (k1, Q(2, 5), Q(2, 3), Q(25, 42), Q(1, 14)),
        (k, Q(1, 2), Q(3, 5), Q(4, 9), Q(7, 45)),
    ):
        assert Q(count, d) / (1 - rho**2) <= eta and p - eta == remain
        assert 2 * Q(1, 10) < rho
    # 第 8.3 小节两个 Chebyshev 项及推出 R >= 1/2 的充分条件。
    a = d - d // 2
    assert 2 * a / Q(a, 4)**2 == Q(32, a)
    assert 2 * d / Q(2 * d, 5)**2 == Q(25, 2 * d)
    assert Q(3 * a, 4) / Q(7 * d, 5) >= Q(1, 4)


def check():
    examples = [trial(i) for i in range(20)]
    nonzero = sum(x for x, _ in examples)
    strict = sum(y for _, y in examples)
    assert nonzero and strict
    for d in range(64, 10001):
        dimensions(d)
    print(f"discrete laws: {len(examples)}, nonzero row charge: {nonzero}, "
          f"strict image bound: {strict}, dimensions: 64..10000")


if __name__ == "__main__":
    check()


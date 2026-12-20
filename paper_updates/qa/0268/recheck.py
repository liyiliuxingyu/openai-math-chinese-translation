"""译库的有限算例。参数按正文录入，不验证连续分布下的一般定理。"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod


def require(ok, case):
    if not ok:
        raise ValueError(case)


def finite_replicas(t):
    # 3 个可能的观测值。每行是一个后验分布和二元消息核的整数权重。
    # 给定观测值，各信号独立重抽样，辅助投影 B 独立于信号和消息。
    obs = ((1, (2, 2, 0, 0), (1, 2)), (2, (0, 1, 1, 2), (3, 0)),
           (1, (1, 0, 2, 1), (0, 3)))
    joint = Counter()
    for weight, posterior, message in obs:
        for x in product(range(4), repeat=t):
            for w, b in product(range(2), repeat=2):
                count = weight * prod(posterior[i] for i in x) * message[w] * (b + 1)
                if count:
                    u = tuple(i % 2 if b else i // 2 for i in x)
                    joint[x, w, b, u] += count
    N = sum(joint.values())
    require(N == 4 * 4**t * 3 * 3, "总质量")

    # 返回 exp(N H)，全程只算整数和有理数。列 0、3 分别指整个元组和投影元组。
    @lru_cache(None)
    def h(*cols):
        freq = Counter()
        for (x, w, b, u), count in joint.items():
            row = (x, w, b, u, x[0], u[0])
            freq[tuple(row[i] for i in cols)] += count
        return F(N**N, prod(v**v for v in freq.values()))

    def info(a, *given):
        return h(a, *given) * h(1, *given) / (h(*given) * h(a, 1, *given))

    def tc(single, block, *given):
        return (h(single, *given) / h(*given))**t * h(*given) / h(block, *given)

    k, kw = tc(4, 0), tc(4, 0, 1)
    p, pw = tc(5, 3, 2), tc(5, 3, 2, 1)
    require(info(4)**t == info(0)*k/kw, "投影前的链式法则")
    require(info(5, 2)**t == info(3, 2)*p/pw, "投影后的链式法则")
    require(info(4, 2, 5) == info(4)/info(5, 2), "单坐标条件互信息")
    require(info(4, 2, 5)**t == info(0, 2, 3)*k*pw/(p*kw), "两式相减")
    require(1 <= p <= k and 1 <= pw <= kw, "数据处理")
    require(info(4, 2, 5)**t <= h(1)*k/p, "副本信息界")


def atoms():
    # 含有重合值和间隙。F 用弱不等号，阈值取所有跳点、端点及其间的中点。
    masses = Counter()
    for r, weight in zip((0, 0, 1, 3, 3, 7), (1, 2, 2, 2, 1, 3)):
        masses[r] += F(weight, 11)
    cdf = {x: sum(w for z, w in masses.items() if z <= x) for x in masses}
    levels = sorted({0, 1, *cdf.values()})
    for u in levels + [(a+b)/2 for a, b in zip(levels, levels[1:])]:
        require(sum(masses[x] for x in masses if cdf[x] <= u) <= u, ("分布函数", u))


def margins(d):
    # 第 8 节。两个维数都要取整。
    k, m = d//8, d//2
    u = k-1
    q = m-u
    require(k+u <= m-2 and q-k-1 == m-2*k > 0, ("合成投影秩", d))
    require(4*(d-1-u-k) >= 3*d and m <= 2*(q-k-1), ("临界核", d))
    require(16*k >= d and 2*m <= d, ("块长和辅助维数", d))
    if d >= 64:
        # 第 7 节。逐次插入中的各个 i 均计算，采用交叉相乘。
        k, ell = d//16, d//4
        for i in range(1, k+1):
            n, q = d-i+1, ell-i+1
            require(n > k+2 and 16*q >= 3*d > 16*k, ("高度", d, i))
            require(2*q <= 3*(q-k) and 3*n <= 16*q and d <= 32*k,
                    ("投影余维", d, i))
        # T 取线性下界以上的首个整数和若干分块边界。
        for T in (d//8+1, 4*k-1, 4*k, 4*k+1, d, d*k+1):
            require(T > d//8 and d*((T+k-1)//k) <= 32*T+d <= 40*T,
                    ("Haar 块数", d, T))


if __name__ == "__main__":
    for t in range(1, 5):
        finite_replicas(t)
    atoms()
    require(F(16, 25) - F(8, 15) == F(8, 75), "终点概率")
    for dim in range(16, 4097):
        margins(dim)
    print("副本数 1–4 的有限实验、含原子分布、维数 16–4096 的适用取整式与终点概率通过。")


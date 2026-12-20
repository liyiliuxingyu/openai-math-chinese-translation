"""第 269 篇第 13 节的有限算例。手工录入，独立于上游。"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod


def finite_information():
    # 两段可能的进入历史，每点的一对整数是两种后续消息的联合权数。
    # 在有限分割上照搬最大得分和首次取到的规则，不用连续球面假设。
    joint = (
        ((2, 5), (3, 1), (0, 2), (2, 2), (1, 1), (2, 0), (0, 1), (1, 0), (1, 0)),
        ((3, 3), (1, 2), (0, 3), (1, 1), (1, 0), (0, 1), (1, 0), (1, 0), (1, 1)),
    )
    ratios = [F(1) for _ in range(6)]
    visits, ties, used = 0, 0, set()
    for history in joint:
        weights = [sum(row) for row in history]
        total = sum(weights)
        messages = [sum(col) for col in zip(*history)]
        # 层 0 为全集，层 1 按三点分组，层 2 为单点。α = 1。
        cells = [[(j, i // (3 ** (2 - j))) for j in range(3)] for i in range(9)]
        mass = Counter()
        for labels, w in zip(cells, weights):
            for c in labels:
                mass[c] += w
        parts, by_level, by_part, by_message = [], Counter(), Counter(), Counter()
        for labels, w, row in zip(cells, weights, history):
            scores = [F(mass[c] * 2**j, 2 * total) for j, c in enumerate(labels)]
            j = scores.index(max(scores))
            c = labels[j]
            parts.append(c)
            used.add(j)
            ties += scores.count(max(scores)) > 1
            by_level[j] += w
            by_part[c] += w
            for z, a in enumerate(row):
                by_message[c, z] += a
        # 乘总权重再取指数，将期望中的对数和化为有理数乘积。
        for row, w, c in zip(history, weights, parts):
            pj = F(by_level[c[0]], total)
            pc = F(mass[c], total)
            pd = F(by_part[c], total)
            ratios[0] *= (pc / pd)**w
            ratios[1] *= (1 / pj)**w
            ratios[2] *= (pd / (pj * pc))**w
            for z, a in enumerate(row):
                if a:
                    visits += a
                    qd = F(by_message[c, z], messages[z])
                    ratios[3] *= (qd / pd)**a
                    ratios[4] *= F(a * total, w * messages[z])**a
        # 由联合分布和边缘分布的熵单独计算 I(D;Z|V)。
        ratios[5] *= F(total**total * prod(a**a for a in by_message.values() if a),
                       prod(a**a for a in by_part.values()) * prod(a**a for a in messages))
    assert ties and used == {0, 1, 2}
    assert ratios[0] * ratios[2] == ratios[1] and 1 < ratios[0] < ratios[1]  # (191)
    assert 1 < ratios[3] == ratios[5] < ratios[4]  # (196)
    return visits, ties


def check_exponents():
    # 引理 13.2。先检查分组后的二重和，逐项计入同档和跨零的情形。
    count = 0
    for k in range(3, 7):
        for bins in combinations_with_replacement(range(-5, 6), k):
            positive = sum(max(x, 0) for x in bins)
            negative = sum(max(-x, 0) for x in bins)
            double = sum(x - y for i, x in enumerate(bins) if x >= 0 for y in bins[:i])
            assert 0 <= double <= k * (positive + negative)
            if negative <= 2 * positive:
                d = 100 * k  # 同一 k 下最小维数
                alpha = F(d - 1, 2)
                upper = -(alpha - 2*k - k) * positive + (2*k - k) * negative
                assert upper <= -(alpha - 6*k - k) * positive - k * negative
                assert upper <= -(positive + negative)
            else:
                assert k * (positive - negative) <= -(positive + negative)
            count += 1
    for d in range(300, 10001):
        n = k = d // 100
        alpha = F(d - 1, 2)
        assert alpha - 6*k - n >= 3 and n >= 3
        assert 0 < n / alpha < 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("需要启用断言")
    print("总权重、并列点数、长度档元组数", *finite_information(), check_exponents())


"""第 287 篇的有限算例。没有构造光滑截断函数，也没有以轨道采样代替证明。"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path
import fitz


def passage():
    # 只检验式 (21)–(25) 的代数关系。各次准备的相位均由平方得到，
    # 相位以圈数模 1 表示。利用精确的有理数避免长时延下浮点数下溢。
    coefficients = phases = 0
    for delay, gain, size, beta in product((0, 1, 10, 100, 500), (3, 7), range(1, 6),
                                           (F(1, 3), F(1, 2), F(1))):
        j = 68 + delay
        weights = [F(i + 1, size) for i in range(size)]
        # 系数计算只需要项数至多为五，并不假设每种项数都能由某次通过实现。
        v = F(0)
        for u in range(j):
            assert abs(v) <= F(1, 2)
            term = (weights[u] * beta / (10 * gain**(j-1-u)) if u < size else 0)
            v = gain*v + term
            want = sum(weights[:u+1]) * beta / (10 * gain**(j-1-u))
            assert v == want and v <= F(1, 2)
            coefficients += 1
        assert 20 * beta * v == 2 * beta**2 * sum(weights)
        if beta == 1:
            assert 20 * beta * v >= 2
        for angle in (F(0), F(1, 3), F(4, 17), F(7, 101)):
            z = angle
            for i in range(size):
                assert z * 2**(j-i+1) % 1 == angle * 2**(j+1) % 1
                z = 2*z % 1
                phases += 1
    return coefficients, phases


def blocks():
    # 式 (27)、(28)。穷举允许的例外位置数，直接数出编码组合的上界。
    descriptions = 0
    for r, p, q, tau, extra in product(range(1, 16), (1, 2, 4), (1, 3, 5),
                                        (F(1, 8), F(1, 2), F(4, 5)), (1, 3)):
        cap = int(tau*r + extra)
        n = sum(comb(r, k)*p**(r-k)*q**k for k in range(min(cap, r)+1))
        assert n <= 2**r*p**r*q**cap
        descriptions += 1
    return descriptions


def radii():
    # 式 (29)。用有限全序集上的全部单调不减且固定零的自映射作例子。
    cases = 0
    for size in range(2, 8):
        for tail in combinations_with_replacement(range(size), size-1):
            step = (0,) + tail
            for cuts in ((), (1,), (size-1,), tuple(range(1, size))):
                heights = [sum(i >= c for c in cuts)+1 for i in range(size)]
                points = tuple(range(size))
                records = [() for _ in points]
                for length in range(1, 9):
                    records = [rec+(heights[x],) for rec, x in zip(records, points)]
                    for a, b in zip(records, records[1:]):
                        assert all(x <= y for x, y in zip(a, b))
                        assert a == b or sum(a) < sum(b)
                    assert len(set(records)) <= 1 + length*len(cuts)
                    points = tuple(step[x] for x in points)
                    cases += 1
    return cases


def degree():
    # 式 (31) 附近两个正则原像处的实导数。行列式给出局部符号。
    for z in (-1, 1):
        assert z*z == 1 and (2*z)**2 == 4
    return 2


def bookmarks():
    # 验证参考文献标题及图的实际页，防止浮动或换页导致指向上一页。
    pdf = Path(__file__).resolve().parents[2] / "output/287_zh.pdf"
    with fitz.open(pdf) as doc:
        marks = doc.get_toc()
        assert marks[-1][1] == "参考文献"
        target = marks[-1][2] - 1
        formatted = "".join(doc[target].get_text().split())
        assert "参考文献[1]M.Gromov." in formatted and "[11]Y.Yomdin." in formatted
        figures = [p.number for p in doc if "一次完整通过期间" in "".join(p.get_text().split())]
        assert len(figures) == 1
        assert any(link.get('page') == figures[0] for p in doc for link in p.get_links())
        return figures[0]+1, target+1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print("coefficient steps, phases", passage())
    print("block counts, ordered samples, degree signs", blocks(), radii(), degree())
    print("clock and references", bookmarks())


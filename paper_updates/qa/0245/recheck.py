"""第 245 篇。精确枚举小规模单元与附录计数表，不依赖第三方库。"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, perm, prod
from pathlib import Path


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *rest = vertices
    for i, b in enumerate(rest):
        for other in matchings(rest[:i]+rest[i+1:]):
            yield ((a, b),) + other


def guard():
    """锁定所复算的公式，正文其余部分由结构检查覆盖。"""
    root = Path(__file__).resolve().parents[2]
    for sub in ("original/0245/build/source", "translated/0245"):
        def contains(name, *fragments):
            text = (root/sub/"sections"/(name+".tex")).read_text(encoding="utf-8")
            for expr in fragments:
                assert "".join(expr.split()) in "".join(text.split()), (sub, name, expr)
        contains("local-averaging", r"g=\frac{w-s}{2}",
                 r"P_j=\frac{\binom gj\binom{h-g}j}{\binom hg}",
                 r"Q_j=\frac{\binom w{2j}\binom{k-w}{2j}}{\binom kw}")
        contains("matching-smoothing",
                 r"D_t=\frac{h!}{\prod_{u\le v}t_{uv}!}",
                 r"\frac{2^{\sum_um_{uu}}\prod_{u\le v}(t_{uv})_{m_{uv}}}{\prod_u(s_u)_{a_u}}",
                 r"2t_{uu}+\sum_{v\ne u}t_{uv}=s_u")
        contains("parity", r"\log(2e)+45(.21+.95\log(.55))<-8")


def local():
    """枚举终端、其余顶点完美匹配与两次独立选取，核对边际和迹公式。"""
    cases = columns = draws = 0
    for k, d in ((6, 2), (8, 2), (8, 4)):
        vertices, h = tuple(range(k)), (k-d)//2
        for y in product((0, 1), repeat=d):
            s = sum(y)
            w = k//2 + ((k//2-s) % 2)
            g = (w-s)//2
            assert w == s+2*g and 0 <= g <= h
            marginal, joint = Counter(), Counter()
            for ends in permutations(vertices, d):
                wanted = sum(1 << u for u, flag in zip(ends, y) if flag)
                for pairs in matchings([v for v in vertices if v not in ends]):
                    support = [wanted + sum((1 << a)+(1 << b) for a, b in chosen)
                               for chosen in combinations(pairs, g)]
                    assert len(support) == comb(h, g)
                    assert all(a.bit_count() == w for a in support)
                    marginal.update(support)
                    joint.update(product(support, repeat=2))
                    columns += 1
            n, total = comb(k, w), joint.total()
            assert len(marginal) == n and len(set(marginal.values())) == 1
            intersection = Counter()
            for (a, b), count in joint.items():
                intersection[(a & b).bit_count()] += count
            theory = mass = Q(0)
            for j in range(min(g, h-g)+1):
                p = Q(comb(g, j)*comb(h-g, j), comb(h, g))
                q = Q(comb(w, 2*j)*comb(k-w, 2*j), n)
                assert Q(intersection[w-2*j], total) == p and q > 0
                theory += p*p/q
                mass += p
            assert mass == 1
            trace = Q(n*n*sum(x*x for x in joint.values()), total*total)
            assert trace == theory
            cases += 1
            draws += total
    print("单元参数、局部列、双样本有序结果", cases, columns, draws)


def compositions(n, length):
    for cuts in combinations(range(1, n), length-1):
        yield tuple(b-a for a, b in zip((0,)+cuts, cuts+(n,)))


def table_checks():
    """固定各单元大小的一个标准划分，枚举所有匹配与可能的部分匹配。"""
    tables = tests = zeros = 0
    for n in (2, 4, 6, 8):
        full = list(matchings(list(range(n))))
        parts = set()
        for edges in full:
            for d in range(n//2+1):
                parts.update(combinations(edges, d))
        for ell in range(1, min(3, n)+1):
            for sizes in compositions(n, ell):
                colors = [i for i, s in enumerate(sizes) for _ in range(s)]
                order = [(i, j) for i in range(ell) for j in range(i, ell)]
                def profile(edges):
                    count = Counter((colors[a], colors[b]) for a, b in edges)
                    return tuple(count[key] for key in order)

                z = factorial(n)//prod(map(factorial, sizes))
                by_table = defaultdict(list)
                for edges in full:
                    by_table[profile(edges)].append(set(edges))
                requests = []
                for edges in parts:
                    m = profile(edges)
                    a = Counter(colors[u] for uv in edges for u in uv)
                    denom = prod(perm(s, a[u]) for u, s in enumerate(sizes))
                    internal = sum(v for (i, j), v in zip(order, m) if i == j)
                    requests.append((set(edges), m, denom, 2**internal))
                for t, group in by_table.items():
                    cross = sum(v for (i, j), v in zip(order, t) if i != j)
                    for u, size in enumerate(sizes):
                        assert sum(((i == u)+(j == u))*v for (i, j), v in zip(order, t)) == size
                    d_t = Q(factorial(n//2)*2**cross, prod(map(factorial, t)))
                    assert d_t/z == Q(len(group), len(full))
                    for chosen, m, denom, flip in requests:
                        numerator = flip*prod(perm(r, q) for r, q in zip(t, m))
                        actual = sum(chosen <= candidate for candidate in group)
                        assert numerator*len(group) == actual*denom
                        tests += 1
                        zeros += actual == 0
                    tables += 1
    print("容许计数表、部分匹配包含概率、其中为零", tables, tests, zeros)


def expansion():
    # 将两条自然对数界同乘 20 后取指数，用 e 的 Taylor 部分和作下界。
    # 对第二条，以 1/9! 为首项、1/10 为公比的几何级数控制剩余各项。
    lo = sum(Q(1, factorial(i)) for i in range(9))
    hi = lo + Q(10, 9*factorial(9))
    # 20 H(.05) < 4.2 及 20[log(2e)+45(.21+.95 log(.55))] < -160。
    assert (20*Q(20, 19)**19)**5 < lo**21
    assert 2**20*hi**369*Q(11, 20)**855 < 1
    assert Q(1, lo**8-1) < 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请关闭优化模式以保留断言。")
    guard()
    expansion()
    local()
    table_checks()

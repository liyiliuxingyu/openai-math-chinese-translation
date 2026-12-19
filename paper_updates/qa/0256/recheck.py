"""第 256 篇的有限例检。仅使用标准库，未验证一般归约或时间下界。"""

from functools import lru_cache
from itertools import combinations, product


# 取 r=3，截取实际类型与一条导线的相邻内部类型，固定一组匹配地址。
# 六个角点按类型和行编号。边 0..5 为水平读数，6..8 为竖直读数。
edges = [(3*t+i, 3*t+(i+1) % 3) for t in (0, 1) for i in range(3)]
edges += [(i, 3+i) for i in range(3)]
blocks = [(i,) for i in range(6)]
blocks += [(i, i+3, i+6, 6+(i+1) % 3) for i in range(3)]
# 第一条边界另取一对匹配标号，对应角点 6 和 7。第十个块的水平边
# 起点与原地址不同，但第二条边界上的竖直读数仍与原图共用。
edges += [(6, 1), (7, 4), (6, 7)]
blocks.append((9, 10, 11, 7))
kind = (0, 0, 0, 1, 1, 1, 0, 1)


def components(indices):
    """用公共角点求连通分支，再用奇偶标记检测是否环绕。"""
    todo = set(indices)
    while todo:
        group = {todo.pop()}
        while True:
            used = {e for i in group for e in blocks[i]}
            corners = {v for e in used for v in edges[e]}
            extend = {i for i in todo
                      if any(v in corners for e in blocks[i] for v in edges[e])}
            if not extend:
                break
            todo -= extend
            group |= extend
        yield tuple(sorted(group))


@lru_cache(None)
def wraps(indices):
    used = {e for i in indices for e in blocks[i]}
    vertices = sorted({v for e in used for v in edges[e]})
    # 若接缝标记是势差，则在每条闭游走上都为偶数。
    for bits in product(range(2), repeat=len(vertices)):
        mark = dict(zip(vertices, bits))
        if all((mark[edges[e][0]] ^ mark[edges[e][1]]) == (e in (2, 5))
               for e in used):
            return False
    return True


@lru_cache(None)
def local(indices, linear, bias, domain):
    used = sorted({e for i in indices for e in blocks[i]})
    corners = sorted({v for e in used for v in edges[e]})
    types = {kind[v] for v in corners}
    assert len(indices) >= 3 or not wraps(indices)
    keep = any(wraps(subset) for subset in combinations(indices, 3))
    addr = set(domain)
    image = {(linear & x) ^ bias for x in addr}
    shifts = []
    # 只含一个类型时，另一个分量是占位值，不施加连接段方程。
    for x, y in product(range(2), repeat=2):
        if types == {0, 1} and ((linear & x) ^ y) != bias:
            continue
        if keep and (x not in addr if 0 in types else y not in image):
            continue
        shifts.append((x, y))
    out = set()
    for bits in product(range(2), repeat=len(corners)):
        m = dict(zip(corners, bits))
        for h in shifts:
            values = {}
            for e in used:
                v, w = edges[e]
                if kind[v] == kind[w]:
                    values[e] = m[v] ^ m[w] ^ (h[kind[v]] if e in (2, 5) else 0)
                else:
                    values[e] = (linear & m[v]) ^ m[w]
            for i in indices:
                if i >= 6:
                    a, b, c, d = (values[j] for j in blocks[i])
                    assert (linear & a) ^ b ^ c ^ d == (bias if i == 8 else 0)
            out.add(sum(values[e] << e for e in used))
    assert out
    return out


def projection_tests():
    checked = late = 0
    for params in product(range(2), range(2), ((0,), (1,), (0, 1))):
        families = {}
        for size in range(5):
            cases = set(combinations(range(9), size))
            cases.update(combinations((0, 4, 8, 9), size))
            for u in sorted(cases):
                # 不同分支的读数名称互不相交。
                family = {0}
                for comp in components(u):
                    piece = local(comp, *params)
                    family = {a | b for a in family for b in piece}
                families[u] = family
                if wraps(u) and not any(wraps(t) for t in combinations(u, 3)):
                    assert u == (0, 4, 8, 9)
                    late += 1
                for v in combinations(u, size-1) if u else ():
                    mask = sum(1 << e for e in {e for i in v for e in blocks[i]})
                    assert {row & mask for row in family} == families[v]
                    checked += 1
    assert late == 12
    return checked, late


def digit_map(x, m, width, step, cyclic):
    ds = [(x // m**i) % m for i in range(width)]
    limit = m-1 if step > 0 else 0
    first = next((i for i, val in enumerate(ds) if val != limit), width)
    if first == width and not cyclic:
        return None
    return sum(((v+step) % m if i <= first else v) * m**i
               for i, v in enumerate(ds))


def temporal_tests():
    checked = 0
    for m, r in ((2, 3), (3, 4), (4, 5), (2, 9), (3, 6)):
        d = r // 3
        q = r - d
        for t, j, step in product(range(m**d), range(m**q), (1, 0, -1)):
            nt = digit_map(t, m, d, 1, False)
            pos = digit_map(j, m, q, step, True) if step else j
            assert nt == (None if t == m**d-1 else t+1)
            assert pos == (j+step) % m**q
            checked += 1
    return checked


def cutoff_tests():
    # 取示例 D=760。用 (m+1) <= m^2 和整数比较核对所选指数的余量。
    checked = 0
    for k in (1_000_001, 1_999_999, 2_000_000, 2_000_001, 9_000_000, 10**9):
        for r in (k, k-1):
            s, p, d = r//1000, r//1_000_000, r//3
            assert 20*s*50 <= r < 50*d and 20*s < r-d
            assert 760 + 12*p <= 760 + 50*p < s
            assert 2*20*k < 10**9*p
            for m in range(2, 130):
                assert m**20 < (m+1)**20 <= m**40
                checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("需要启用断言")
    projections, first_four = projection_tests()
    digits, cutoffs = temporal_tests(), cutoff_tests()
    print("单块删除投影", projections, "四块时首次环绕", first_four,
          "时空地址", digits, "指数与区间", cutoffs)


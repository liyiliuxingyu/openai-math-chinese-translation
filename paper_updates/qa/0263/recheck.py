"""第 263 篇的有限样例。独立编写，未模拟通用求值器，也未验证渐近结论。"""
from functools import reduce
from itertools import accumulate, product
from operator import xor


def mul(a, b):
    # F_2[X] / (X^3 + X + 1) 中的乘法
    out = 0
    while b:
        if b & 1:
            out ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return out


def prod(xs):
    return reduce(mul, xs, 1)


def total(xs):
    return reduce(xor, xs, 0)


def weights(nodes):
    ans = []
    for s in nodes:
        d = prod(s ^ t for t in nodes if s != t)
        inv, = (i for i in range(1, 8) if mul(i, d) == 1)
        ans.append(inv)
    return ans


def interpolation():
    checks = 0
    for d in (1, 2):
        words = list(product((0, 1), repeat=d))
        nodes = list(range(d + 1))
        w = weights(nodes)

        def basis(u, z):
            return prod(x if bit else z[-1] ^ x for bit, x in zip(u, z[:-1], strict=True))

        def extend(f, z):
            return total(basis(u, z) for u, bit in zip(words, f, strict=True) if bit)

        for z in product(range(8), repeat=d + 1):
            assert total(basis(u, z) for u in words) == prod([z[-1]] * d)
            for u in words:
                a = u + (1,)
                offsets = [tuple(x ^ mul(s, y) for x, y in zip(z, a, strict=True))
                           for s in nodes]
                values = [total(mul(weight, basis(v, y))
                                for weight, y in zip(w, offsets, strict=True)) for v in words]
                assert values == [int(u == v) for v in words]
                for f in product((0, 1), repeat=len(words)):
                    got = total(x for x, bit in zip(values, f, strict=True) if bit)
                    assert got == f[words.index(u)] == extend(f, a)
                    checks += 1
    return checks


def offsets():
    checks = 0
    for cap in range(2, 8):
        for moves in product((-1, 0, 1), repeat=cap):
            walk = list(accumulate(moves, initial=0))
            for b in range(1, 9):
                hits = []
                for offset in range(b):
                    start, end = (-cap - offset) // b, (cap - offset) // b
                    assert b * (end - start + 1) <= 2*b + 2*cap
                    blocks = [(x-offset) // b for x in walk]
                    assert start <= min(blocks) <= max(blocks) <= end
                    hits.append(sum(p != q for p, q in zip(blocks, blocks[1:])))
                assert sum(hits) == sum(map(abs, moves))
                assert min(hits) * b <= cap
                checks += 1
    return checks


def replay():
    # 两个二比特块。0、1 为活动控制码，2 为吸收终态，3 为无效码。
    def select(z):
        return int(z == 1)

    def visit(z, buf):
        if z >= 2:
            return 2, buf
        return (2 if buf == 3 else (z ^ (buf & 1))), (buf + 1) % 4

    def local(i, history, buf):
        valid = True
        for z, nxt in zip(history, history[1:]):
            if select(z) == i:
                out, buf = visit(z, buf)
                valid &= out == nxt
        return valid, buf

    checks = 0
    for m in range(3):
        for z0, a, b in product(range(4), repeat=3):
            state, buffers, ref = z0, [a, b], []
            for _ in range(m):
                i = select(state)
                state, buffers[i] = visit(state, buffers[i])
                ref.append(state)
            accepted = []
            for suffix in product(range(4), repeat=m):
                hist = (z0,) + suffix
                tests = [local(0, hist, a), local(1, hist, b)]
                if all(pair[0] for pair in tests):
                    accepted.append(suffix)
                    assert [pair[1] for pair in tests] == buffers
                checks += 1
            assert accepted == [tuple(ref)]
    predicates = list(product((0, 1), repeat=2))
    for p, q in product(predicates, repeat=2):
        assert {(a,b) for a,b in product((0, 1), repeat=2) if p[a] and q[b]} != {(0,0),(1,1)}
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("需要开启断言")
    print("interpolation", interpolation(), "walks/widths", offsets(), "prefixes", replay())


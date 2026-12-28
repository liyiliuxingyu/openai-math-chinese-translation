"""第 326 篇。有限符号表、群环小例和局部系数核验，不作一般存在性证明。"""
from collections import Counter
from itertools import product
from pathlib import Path
import re


def check_table(src):
    entries = re.findall(r"(\d+)\s*&\s*\\texttt\{((?:[-+]|\{[-+]\})+)\}", src)
    assert len(entries) == 7
    rows = {}
    for n, item in entries:
        n = int(n)
        s = item.replace("{", "").replace("}", "")
        assert n not in rows and len(s) == n
        a = [1 if x == "+" else -1 for x in s]
        for t in range(1, n):
            assert abs(sum(x*y for x, y in zip(a, a[t:]))) <= 1
        rows[n] = s
    assert sorted(rows) == [2, 3, 4, 5, 7, 11, 13]
    return rows


def sequences():
    # 每个符号串的第 j 位为 1 表示 a_j=-1。另用直接行内积核对循环正交性。
    barker = Counter()
    orthogonal = Counter()
    ranks = []
    for n in range(1, 17):
        mask = (1 << n)-1
        for D in range(1 << n):
            k = D.bit_count()
            C = [n-t-2*((D ^ (D >> t)) & ((1 << (n-t))-1)).bit_count() for t in range(n)]
            ok = all(abs(c) <= 1 for c in C[1:])
            P = []
            for t in range(n):
                rotated = (D >> t) | ((D << (n-t)) & mask)
                corr = n-2*(D ^ rotated).bit_count()
                assert corr == n-4*k+4*(D & rotated).bit_count()
                assert (corr-n) % 4 == 0
                if t:
                    assert corr == C[t]+C[n-t]
                    assert (C[t]-(n-t)) % 2 == 0
                P.append(corr)
            assert sum(P) == (n-2*k)**2
            if ok:
                barker[n] += 1
                if n > 2 and not n % 2:
                    assert n % 4 == 0 and C[2] == C[n-2] == 0 and not any(P[1:])
            if not any(P[1:]):
                orthogonal[n] += 1
                rows = [[1-2*((D >> ((j-i) % n)) & 1) for j in range(n)] for i in range(n)]
                for i, j in product(range(n), repeat=2):
                    assert sum(x*y for x, y in zip(rows[i], rows[j])) == n*(i == j)
                ranks.append((n, k))
    assert sorted(barker) == [1, 2, 3, 4, 5, 7, 11, 13]
    assert orthogonal == {1: 2, 4: 8}
    return sum(1 << n for n in range(1, 17)), sorted(barker.items()), Counter(ranks)


def convolution(a, b):
    n = len(a)
    assert len(b) == n
    return [sum(x*b[(j-i) % n] for i, x in enumerate(a)) for j in range(n)]


def star(a):
    return [a[0]]+a[:0:-1]


def group_ring():
    # 第 2 节投影下的差与半和。在模 8 下逐对检验取半所需的同余。
    odds = [-7, -5, -3, -1, 1, 3, 5, 7]
    for a, b in product(odds, repeat=2):
        assert a*a % 8 == 1
        if (a-b) % 4 == 0:
            assert (a+b) % 4 == 2
    for s in range(2, 13):
        assert (1 << (s+1)) % 8 == 0
        for u in odds:
            assert 4*u*u % 8 == 4

    # 第 3 节。对奇素数 p，比较阶 p 时的反例与阶 p^2 时的投影。
    for p in (3, 5, 7):
        J = [1]*p
        assert convolution(J, J) == [p]*p
        F = [p-2]+[-2]*(p-1)
        assert convolution(F, star(F)) == [p*p]+[0]*(p-1)
        # 模 1+X+...+X^{p-1} 的余式是常数 p，而 F(1)=-p。
        assert [x-F[-1] for x in F[:-1]] == [p]+[0]*(p-2)
        assert sum(F) == -p and (-1) % p != 1
        n = p*p
        G = [F[i//p] if i % p == 0 else 0 for i in range(n)]
        for j in range(n):
            x = G[j:]+G[:j]
            assert convolution(x, star(x)) == [p*p]+[0]*(n-1)
            projected = [sum(x[r::p]) for r in range(p)]
            assert projected == [-p if r == (-j) % p else 0 for r in range(p)]
            lowered = [z//p for z in projected]
            assert convolution(lowered, star(projected)) == [p]+[0]*(p-1)


def signs():
    # 高斯整数以 (实部, 虚部) 表示。先清除 c_S 的分母，只核对逐系数公式。
    checked = 0
    for a, b, c, d in product((-1, 1), repeat=4):
        C = (a+b+c+d)//2
        D = (a-b+c-d)//2
        x, y = (a-c)//2, (b-d)//2
        h = (b+d)//2
        u, v = (c-1)//2, (d-1)//2
        assert D-C == -2*h
        assert (x-C, y) == (-h-c, h-d)
        assert (c, d) == (1+2*u, 1+2*v)
        # (g-c)/(1+i) = i b - 1 - (1-i)U，逐分量相加后模 1+i 约化。
        r, s = -1-u-v, h-v+u
        assert (r-s, r+s) == (x-C, y)
        assert (r-h+s) % 2 == 1
        if (a, b, c, d) == (1, 1, 1, -1):
            assert (C, D, x, y) == (1, 1, 0, 1)
        checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    root = Path(__file__).resolve().parents[2]
    en = root/"original/0326/build/sections/contradiction.tex"
    zh = root/"translated/0326/sections/contradiction.tex"
    assert check_table(en.read_text(encoding="utf-8")) == check_table(zh.read_text(encoding="utf-8"))
    print("enumeration", sequences())
    group_ring()
    print("group ring examples passed, signed coefficient cases", signs())

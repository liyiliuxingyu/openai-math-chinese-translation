"""0258，有限实例复算。只用标准库，不构成一般性证明。"""
from itertools import permutations, product
from math import prod


def prediction():
    # M={0,1} 按乘法作用于 F_2。遍历向量对的全部 24 种次序。
    bits = (0, 1)
    pairs = tuple(product(bits, repeat=2))
    checks = forced = imperfect = 0
    for actual, predicted in product(product(bits, repeat=5), repeat=2):
        t, guess = prod(actual), prod(predicted)
        good = [actual[:i] == predicted[:i] and prod(actual[i+1:]) == prod(predicted[i+1:])
                for i in range(4)]
        for order in permutations(pairs):
            elig = [(x, y) for i, (x, y) in enumerate(order)
                    if good[i] and x * guess == y]
            assert len(elig) < 2 or t == guess
            beta = 0 if t == guess or not elig else (elig[0][1] - elig[0][0] * t) % 2
            assert all(y == (x * t + beta) % 2 for x, y in elig)
            if actual == predicted:
                assert {x for x, _ in elig} == set(bits)
            forced += beta
            imperfect += (len(elig) > 1 and actual != predicted)
            checks += 1
    assert checks == 24576 and forced and imperfect
    return checks, forced, imperfect


def grid():
    # 只核对单个坐标的局部估计。N=401 不用于构造含 400 条边的完整时钟。
    n, k = 401, 400

    def distance(x, modulus=n):
        return min(x % modulus, -x % modulus)

    def around(centers):
        return [x for x in range(n)
                if min(distance(6*x-n*c, 6*n) for c in centers)*16 <= 6*n]

    a, d = around((0, 1, 3)), around((2, 4, 5))
    assert {(x+y) % n for x in a for y in d} == set(range(n))
    gap = min(distance(x-y) for x in a for y in d)
    assert 24*gap >= n
    points = [(2*j*n+k)//(2*k) for j in range(k)]
    assert all(2*abs(k*x-n*j) <= k for j, x in enumerate(points))
    radius = max(min(distance(u+x) for x in points) for u in range(n))
    assert 100*radius < n
    return len(a), len(d), gap, radius


def crossings():
    # L=3, D=7, h=1，包含全部移位窗口。第一种估计另取 d=10。
    centers = range(8)
    pool = range(-4, 12)
    studies = separated = best = margin = 0
    for mask in range(1 << len(pool)):
        marks = [x for i, x in enumerate(pool) if mask >> i & 1]
        first = {z: next((x for x in marks if abs(x-z) <= 3), None) for z in range(-1, 9)}
        hits = sum(first[z] is None and z+4 in marks for z in centers)
        assert hits <= 1
        margin = max(margin, hits)
        if all(y-x >= 10 for x, y in zip(marks, marks[1:])):
            count = sum(not (first[z-1] == first[z] == first[z+1]) for z in centers)
            assert count <= 6
            best = max(best, count)
            separated += 1
        studies += 1
    assert studies == 65536 and separated == 38 and margin == 1
    return studies, separated, best, margin


if __name__ == "__main__":
    print("prediction", prediction())
    print("grid", grid())
    print("search", crossings())

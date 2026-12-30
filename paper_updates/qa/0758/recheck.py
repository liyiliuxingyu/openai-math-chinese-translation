"""Exact finite tests for 0758. No independent verification of theorems."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import ceil, prod
from pathlib import Path


def check(ok, what):
    if not ok:
        raise ValueError(what)


def determinant(matrix):
    """Bareiss elimination with row exchanges and a check on every division."""
    a = [row[:] for row in matrix]
    sign, last = 1, 1
    n = len(a)
    for i in range(n - 1):
        if a[i][i] == 0:
            k = next((j for j in range(i + 1, n) if a[j][i]), None)
            if k is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                a[j][k], rem = divmod(pivot * a[j][k] - a[j][i] * a[i][k], last)
                check(rem == 0, "inexact Bareiss division")
        last = pivot
    return sign * a[-1][-1] if n else 1


def minor(matrix, omit):
    keep = [i for i in range(len(matrix)) if i not in omit]
    return determinant([[matrix[i][j] for j in keep] for i in keep])


def forest(n, edges):
    component = list(range(n))
    for i, j in edges:
        s, t = component[i], component[j]
        if s == t:
            return False
        component = [s if c == t else c for c in component]
    return True


def matching(matrix, edges):
    n = len(matrix)
    total = perfect = 0
    for k in range(n // 2 + 1):
        for pairs in combinations(edges, k):
            used = {v for pair in pairs for v in pair}
            if len(used) == 2 * k:
                perfect += 2 * k == n
                term = prod(-matrix[i][j] ** 2 for i, j in pairs)
                total += term * prod(matrix[i][i] for i in range(n) if i not in used)
    return total, perfect


def trees():
    # def:matching, int:matching, intro:rr, cr:forest-zeros.
    # One positive integral square root per edge. Three choices of diagonal.
    counts, perfect_counts = [], []
    leaf_cases = stars = 0
    for n in range(1, 7):
        count = perfect = 0
        for length in range(n):
            for edges in combinations(combinations(range(n), 2), length):
                if not forest(n, edges):
                    continue
                count += 1
                a = [[0] * n for _ in range(n)]
                for i, j in edges:
                    a[i][j] = a[j][i] = 1 + (5 * i + 3 * j + n) % 7
                degrees = [sum(bool(x) for x in row) for row in a]
                for widths in ([0] * n, [i + 2 for i in range(n)],
                               [(i * 3 + count) % 9 - 4 for i in range(n)]):
                    for i, w in enumerate(widths):
                        a[i][i] = w
                    det = determinant(a)
                    total, p = matching(a, edges)
                    check(p <= 1 and det == total, ("forest", a))
                    if not any(widths):
                        check(bool(det) == bool(p), "zero widths")
                        if p:
                            check((-1) ** (n // 2) * det > 0, "perfect matching sign")
                    if max(degrees) == len(edges):
                        explicit = prod(widths)
                        for i, j in edges:
                            explicit -= a[i][j] ** 2 * prod(
                                widths[k] for k in range(n) if k not in (i, j))
                        check(det == explicit, "star")
                        stars += 1
                    for i, d in enumerate(degrees):
                        if d == 1:
                            j = next(k for k in range(n) if i != k and a[i][k])
                            value = widths[i] * minor(a, {i}) - a[i][j] ** 2 * minor(a, {i, j})
                            check(det == value, ("leaf", a, i))
                            leaf_cases += 1
                perfect += p
        counts.append(count)
        perfect_counts.append(perfect)
    check(counts == [1, 2, 7, 38, 291, 2932], counts)
    print("Labeled forests n=1..6:", counts, "with a perfect matching:", perfect_counts)
    print("Determinant vs matching sum:", 3 * sum(counts), "stars:", stars, "leaf tests:", leaf_cases)

    # In the triangle the orientations give two additional terms. This
    # compares two polynomials only. It does not assign any value to chi.
    vals = (1, 2, 5)
    widths = (-3, 0, 4)
    triangle = 0
    for x, y, z in product(vals, repeat=3):
        for u, v, w in product(widths, repeat=3):
            a = [[u, x, z], [x, v, y], [z, y, w]]
            m, _ = matching(a, ((0, 1), (1, 2), (0, 2)))
            check(determinant(a) - m == 2 * x * y * z, "oriented cycles")
            triangle += 1
    # cr:four-axis-example, vertex order u1, u2, v1, v2.
    samples = 0
    for x, y in product(vals, repeat=2):
        for h, k in product((0,) + vals, repeat=2):
            for s, t in product(widths, repeat=2):
                a = [[0, 0, x, h], [0, 0, 0, y], [x, 0, s, k], [h, y, k, t]]
                check(determinant(a) == x ** 2 * y ** 2, "two solid edges")
                samples += 1
    print("Triangle determinant corrections:", triangle, "four-axis determinants:", samples)


def counts():
    # intro:width-example in units of log p. For B=0 the count stays 3.
    samples = 0
    for p, a, h, n in product((2, 3, 5), range(-1, 4), range(8), range(1, 4)):
        bound, step = F(p) ** (n * a), p ** ceil(F(n * h, 3))
        lim = int(bound)
        actual = sum(k % step == 0 for k in range(-lim, lim + 1))
        check(actual == 1 + 2 * (bound // step), "sections")
        if a == h == 0:
            check(actual == 3, "zero divisor")
        samples += 1
    # ex:cr-zero. Include saturation and the equality Ks=Ka.
    jets = 0
    for a, h, k in product(range(1, 6), range(22), (1, 2, 5, 32, 100)):
        s = F(h, 3)
        size = k * a + 1
        kept = sum(j >= int(k * s) for j in range(size))
        error = F(kept, size) - max(1 - s / a, 0)
        check(0 <= error < F(2, size), "monomial count")
        jets += 1
    # cr:identity-pencil-value. Heights are integral multiples of log 2,
    # with None used for a zero coefficient. No floating point arithmetic.
    def score(v, beta):
        return min(c + beta * j for j, c in enumerate(v) if c is not None)
    pencils = 0
    for v in product((None, -1, 0, 1, 3), repeat=4):
        if any(c is not None for c in v):
            for beta in (F(1, 3), F(1), F(5, 2)):
                m = score(v, beta)
                check(score((None,) + v, beta) == m + beta, "X")
                check(score(v + (None,), beta) == m, "Y")
                pencils += 1
    print("Integer section counts:", samples, "jet counts:", jets, "pencil shifts:", pencils)


def flags():
    # int:three-lines, ex:cr-projection. Subspaces of F_2^2 as sets.
    plane, zero = set(range(4)), {0}
    lines = [{0, x} for x in (1, 2, 3)]

    def add(U, V):
        return {x ^ y for x in U for y in V}

    def flag_sum(f, g):
        # kth level is sum over i+j=k of f_i intersect g_j.
        levels = []
        for k in range(len(f) + len(g) - 1):
            sub = zero
            for i, u in enumerate(f):
                if 0 <= k - i < len(g):
                    sub = add(sub, u & g[k - i])
            levels.append(sub)
        return levels

    for U, V, P in permutations(lines):
        x, y, z = [plane, U], [plane, V], [plane, P]
        xy = flag_sum(x, y)
        check(xy == [plane, plane, zero], "complementary lines")
        check(flag_sum(xy, z) == [plane, plane, P, zero], "left bracketing")
        check(flag_sum(x, flag_sum(y, z)) == [plane, plane, U, zero], "right bracketing")

        def project(f):
            return [{frozenset(add({v}, P)) for v in u} for u in f]
        q = project([plane])[0]
        # In the quotient represent a coset by its least element.
        def rep(f):
            return [{min(c) for c in level} for level in project(f)]
        check(len(q) == 2 and len(project(xy)[2]) == 1, "sum then project")
        check(len(flag_sum(rep(x), rep(y))[2]) == 2, "project then sum")

    # cr:two-disclosures, dimension inequality for three sectors.
    dims = []
    for mask in range(8):
        sub = set(plane)
        for i in range(3):
            if mask & (1 << i):
                sub &= lines[i]
        dims.append(len(sub).bit_length() - 1)
    for a, b in product(range(8), repeat=2):
        check(dims[a] + dims[b] <= dims[a & b] + dims[a | b], "dimension inequality")

    pairs = list(product(range(2), repeat=2))
    for first, second in pairs:
        before, after = {}, {}
        for x, y in pairs:
            known = (x if first else None, y if second else None)
            before.setdefault(known, set()).add((x + y) % 2)
            after.setdefault((known, (x + y) % 2), set()).add(x)
        check(all(len(v) == 1 for v in before.values()) == bool(first and second), "first disclosure")
        check(all(len(v) == 1 for v in after.values()) == bool(first or second), "second disclosure")
    check(len({((x + y) % 2, x) for x, y in pairs}) == 4, "disclosures determine input")
    # int:three-letters, exponentials of the logarithmic costs.
    def cost(letters):
        return F(len(letters), max(letters.count(t) for t in letters))
    check(cost([1, 0]) == 2 > cost([1, 0, 0]) == F(3, 2), "two fibers")
    print("Plane flags: 6 orders, 64 sector pairs, 4 disclosure patterns, two fiber costs")


def contacts():
    # int:four-labels. Divide every similarity by c.
    for p in (2, 3, 5, 7):
        chosen = {2, 3}
        mask = [max(p ** min(i, j) for j in range(4) if (i in chosen) != (j in chosen))
                for i in range(4)]
        check(mask == [1, p, p, p] == [min(p ** min(i, 2), p) for i in range(4)], "charges")
        check(chosen | {0} == set(range(4)) - {1}, "red")
    # seed:guard-example. A horizontal tape of h cells and vertical
    # positions [0,b). Count surviving cells in the quotient directly.
    guards = 0
    for h, unit, t, r, b in product((1, 2, 5), (1, 2, 3), range(6), range(7), range(19)):
        cells = sum(unit * r <= j < unit * t for j in range(b) for _ in range(h))
        loss = h * (max(b - unit * r, 0) - max(b - unit * max(r, t), 0))
        check(cells == loss, "guard rank")
        if b >= unit * t:
            check(loss == h * unit * max(t - r, 0), "guard plateau")
        guards += 1
    # wild:inertia-example. Test the normalized counting weights on
    # nested cyclic subgroups. No assertion of local-field realization.
    inertia = 0
    for e, sizes in ((2, [2]), (4, [4, 4, 2]), (6, [6, 3, 3]), (12, [12, 4, 4, 2, 2])):
        groups = [set(range(0, e, e // k)) for k in sizes]
        for g in range(1, e):
            result = F(1, e)
            for group in groups[1:]:
                result += F(len(group), e) * F(int(g in group), len(group))
            check(result == F(sum(g in group for group in groups), e), "inertia weight")
            inertia += 1
    print("Four-label masks: 4, guard ranks:", guards, "inertia weights:", inertia)


def group_checks():
    # ex:rr-cubics. Test the combinatorics of the colors H and Hh in S_3.
    G = list(permutations(range(3)))
    def mul(g, h):
        return tuple(g[i] for i in h)
    lists = []
    for i in range(3):
        H = {g for g in G if g[i] == i}
        maximal = set()
        for h in G:
            shifted = {mul(g, h) for g in H}
            if shifted == H:
                maximal.add(h)
            else:
                check(not shifted & H, "cosets")
        check(maximal == H and len(H) == 2, "stabilizer")
        lists.append(frozenset(maximal))
    check(len(set(lists)) == 3, "three subgroups")
    # int:finite-sharp. Check only the sequence of coefficient groups.
    tested = 0
    for p, r, s in product((2, 3, 5), range(1, 4), range(1, 4)):
        a, b = p ** r, p ** s
        image = {b * x % (a * b) for x in range(a)}
        fibers = [set() for _ in range(b)]
        for y in range(a * b):
            fibers[y % b].add(y)
        check(len(image) == a and image == fibers[0], "exact at first and second groups")
        check(all(len(f) == a for f in fibers), "quotient")
        tested += 1
    print("S3 stabilizers: 3, exact sequences of cyclic coefficient groups:", tested)


def main():
    base = Path(__file__).resolve().parents[2]
    for rel, digest in (
        ("original/0758/build/main.tex", "4451ae992822dce548aab3df5862002a4883bafec0f4478838a4e368aac8f36f"),
        ("translated/0758/main.tex", "9a085d53df9137984ec809adae0395c5c209ae2a1fdf94753922b5e72099af37"),
    ):
        check(sha256((base / rel).read_bytes()).hexdigest() == digest, rel)
        print(rel, digest)
    counts()
    flags()
    contacts()
    trees()
    group_checks()
    print("Finite checks only. No independent verification of cohomology or general theorems.")


if __name__ == "__main__":
    main()

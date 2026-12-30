"""Finite calculations for paper 0759. These checks do not prove the general theorems."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, floor, gcd, isqrt, prod
from pathlib import Path


def check(ok, name):
    if not ok:
        raise ValueError(name)


# Finite identities in Part I of 0759. These tests do not verify the theorems.
def det(a):
    """Integer determinant by row expansion, skipping zero coefficients."""
    return sum((-1) ** i * x * det([b[:i] + b[i + 1:] for b in a[1:]])
               for i, x in enumerate(a[0]) if x) if a else 1


def balls():
    # fig:ball-scales, int:crt and the two estimates following int:projectionbound.
    counts = []
    for a in range(31):
        shell = [abs(i) + abs(j) for i, j in product(range(-a, a + 1), repeat=2)]
        counts.append(sum(v <= a for v in shell))
        check(counts[-1] == 2 * a * (a + 1) + 1, "diamond")
        check(shell.count(a) == (4 * a if a else 1), "shell")
    print("Diamond radii 0..30; counts at 3 and 9:", counts[3], counts[9])
    totals = 0
    for length in range(25):
        for m in range(length + 1, 42):
            for z, h in product(range(length + 1), range(m - length)):
                totals += 1
                check(z + h == (z + h) % m and (-h) + (z + h) == z, "lifting two summands")
        for k in range(1, 42):
            sizes = [(j + 1) * (length + 1) // k - j * (length + 1) // k for j in range(k)]
            check(sum(sizes) == length + 1 and max(sizes) == 1 + length // k, "bins")
    for m, h in product(range(1, 101), repeat=2):
        s = isqrt(m * h)
        check(h * s * s <= m * (h + 1) ** 2, "first reassembly factor")
        check(m * h <= (s + 1) ** 2, "second reassembly factor")
    print("No-wrap triples:", totals, "bin counts:", 25 * 41, "reassembly bounds:", 10_000)


def shifts():
    # ad:invisible-example. N_n has its ones immediately above the diagonal.
    cases = 0
    for n in (1, 2, 4, 8, 16):
        for a in (2, 3, 5, 6):
            x = [[a * (i == j) - (j == i + 1) for j in range(n)] for i in range(n)]
            check(det(x) == a ** n, "full determinant")
            check(det([row[1:] for row in x[:-1]]) == (-1) ** (n - 1), "corner minor")
            y = [[F(1, a ** (j + 1 - i)) if j >= i else F(0) for j in range(n)] for i in range(n)]
            for l, r in ((x, y), (y, x)):
                for i, j in product(range(n), repeat=2):
                    check(sum(l[i][t] * r[t][j] for t in range(n)) == (i == j), "finite inverse")
            if a ** n <= 10_000:
                for m in range(1, 29):
                    values = {m * j % (a ** n) for j in range(a ** n)}
                    check(len(values) * gcd(m, a ** n) == a ** n, "image size")
                    cases += 1
    print("Shift matrices: 20; two-sided inverse checks: 40; cyclic image sizes:", cases)


def polynomial():
    # An elliptic special value. No L-value or conductor is inferred here.
    # After clearing the Laurent denominators, both sides have degree <= 4
    # in x and <= 3 in y. Check on a larger grid over the rationals.
    for x, y in product((F(t) for t in (-4, -3, -2, -1, 1, 2, 3, 4)), repeat=2):
        u = -x * y
        v = (u - 1) * x
        p = 1 + x + 1 / x + y + 1 / y
        check(v ** 2 + u * v - u * (u - 1) ** 2 == (1 + x * y) * x * x * y * p, "substitution")
    a1, a2, a3, a4, a6 = 1, -2, 0, 1, 0
    b2, b4, b6 = a1 * a1 + 4 * a2, a1 * a3 + 2 * a4, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    check((c4, delta) == (1, -15), "invariants")
    print("Polynomial substitution: 64 pairs; c4 and discriminant:", c4, delta)


def matching_sum(a, vertices):
    if not vertices:
        return 1
    i, *others = vertices
    return (abs(a[i][i]) * matching_sum(a, others)
            + sum(a[i][j] ** 2 * matching_sum(a, [x for x in others if x != j])
                  for j in others if a[i][j]))


def forest(n, edges):
    components = list(range(n))
    for i, j in edges:
        v, w = components[i], components[j]
        if v == w:
            return False
        components = [v if c == w else c for c in components]
    return True


def matchings():
    # r(P) with b=1 and square edge weights. Compare with the signed
    # determinant for forests and the zero-width independent half cases.
    forests = unique = zero = odd = 0
    for k in (1, 2, 3):
        n = 2 * k
        cross = [(i, j + k) for i in range(k) for j in range(k)]
        right = list(combinations(range(k, n), 2))
        for bits in product((False, True), repeat=len(cross)):
            edges = [e for e, b in zip(cross, bits) if b]
            a = [[0] * n for _ in range(n)]
            for i, j in edges:
                a[i][j] = a[j][i] = 1 + (3 * i + 2 * j) % 5
            if forest(n, edges):
                for t in (0, 1, 2):
                    for i in range(n):
                        a[i][i] = (-1 if i < k else 1) * ((i + 1) * t % 5)
                    check((-1) ** k * det(a) == matching_sum(a, list(range(n))), "signed forest")
                    forests += 1
            matches = [p for p in permutations(range(k, n)) if all(a[i][j] for i, j in enumerate(p))]
            if len(matches) > 1:
                continue
            predicted = prod(a[i][j] ** 2 for i, j in enumerate(matches[0])) if matches else 0
            if matches:
                left, dest = set(range(k)), set(range(k, n))
                while left:
                    leaf = [i for i in left if sum(bool(a[i][j]) for j in dest) == 1]
                    check(leaf, "missing leaf")
                    left.remove(leaf[0])
                    dest.remove(matches[0][leaf[0]])
            else:
                check(any(len({j for i in sub for j in range(k, n) if a[i][j]}) < r
                          for r in range(1, k + 1) for sub in combinations(range(k), r)), "Hall")
            for i in range(n):
                a[i][i] = 0 if i < k else i + 2
            for mask in product((0, 1), repeat=len(right)):
                for (i, j), flag in zip(right, mask):
                    a[i][j] = a[j][i] = flag * (i + j)
                check((-1) ** k * det(a) == predicted, "independent half")
                unique += bool(matches)
                zero += not matches
                odd += any(a[i][j] and a[i][v] and a[j][v] for i, j, v in combinations(range(n), 3))
    print("Signed forest determinants:", forests, "unique matchings:", unique,
          "Hall obstructions:", zero, "of these with triangles:", odd)


def witnesses():
    # universal-dual-numbers with small prime fields.
    for p in (2, 3, 5, 7, 11):
        def mul(x, y):
            return x[0] * y[0] % p, (x[0] * y[1] + x[1] * y[0]) % p
        e, one, zero = (0, 1), (1, 0), (0, 0)
        check(mul(e, e) == zero and mul(zero, e) == zero and mul(e, one) == e, "witnesses")
        check(not any(mul(h, e) == zero and mul(e, h) == e for h in product(range(p), repeat=2)),
              "null homotopy")
    print("Dual-number example: separate witnesses and no common homotopy in 5 fields")


def finite():
    balls()
    shifts()
    polynomial()
    matchings()
    witnesses()


# Finite checks for the stars and transfers in Part II.
# These computations say nothing about passage to infinite limits.
def star_samples():
    # TR:stardef. Use coordinates u_i = exp(t_i), positive rationals.
    # After interchanging root and leaf the value w_r(-x) is exp(x) * w_i(x).
    samples = equalities = 0
    for ur, ui, ar, ai, w in product(map(F, range(1, 6)), repeat=5):
        lhs = ai + (ur / ui) * ar
        new_w = (ui / ur) * w
        ok = lhs < w
        check(ok == (ui * ai + ur * ar < ui * w) == (ar + (ui / ur) * ai < new_w),
              "reversing the edge")
        check((lhs == w) == (ar + (ui / ur) * ai == new_w), "strict boundary")
        samples += 1
        equalities += lhs == w
    print("Star orientation:", samples, "including", equalities, "boundary equalities")


def join_samples():
    # Faces are sets of signed labels, ordered by absolute label, with no ± pair.
    # Positive vertices are targets, negative vertices are sources.
    rows = flags = 0
    for n in range(2, 8):
        faces = [tuple((j + 1) * x for j, x in enumerate(word) if x)
                 for word in product((-1, 0, 1), repeat=n) if any(word)]
        counts = [sum(len(f) == q for f in faces) for q in range(1, n + 1)]
        check(counts == [comb(n, q) * 2**q for q in range(1, n + 1)], "join f-vector")
        if n == 3:
            over_one = {f for f in faces if tuple(x for x in f if x > 0) == (1,)}
            check(counts == [6, 12, 8] and over_one == {(1,), (1, -2), (1, -3), (1, -2, -3)},
                  "octahedron and row over A1")
        sizes = {}
        for f in faces:
            target = tuple(x for x in f if x > 0)
            if target:
                sizes[target] = sizes.get(target, 0) + 1
            boundary = {}
            # Each codimension-two face should have total incidence coefficient zero.
            if len(f) >= 3:
                for i in range(len(f)):
                    e = f[:i] + f[i + 1:]
                    for j in range(len(e)):
                        v = e[:j] + e[j + 1:]
                        boundary[v] = boundary.get(v, 0) + (-1) ** (i + j)
                check(not any(boundary.values()), "alternating boundary squared")
                flags += len(boundary)
            def sign(face):
                return (-1) ** sum(x < 0 < y for x, y in combinations(face, 2))
            # Put target labels first. The source differential picks up (-1)^|S|.
            for i, x in enumerate(f):
                if x < 0 and target:
                    e = f[:i] + f[i + 1:]
                    j = sum(y < 0 for y in f[:i])
                    check((-1) ** i * sign(f) == (-1) ** (len(target) + j) * sign(e),
                          "source orientation in a row")
        for t, count in sizes.items():
            check(count == 2 ** (n - len(t)), "insertion cube")
            rows += 1
    print("Deleted join: octahedron 6/12/8, rows:", rows, "two-step incidences:", flags)


def column_rank(columns):
    pivots = {}
    for column in columns:
        c = list(map(F, column))
        for i in range(len(c)):
            if not c[i]:
                continue
            if i not in pivots:
                pivots[i] = [x / c[i] for x in c]
                break
            c = [x - c[i] * y for x, y in zip(c, pivots[i])]
    return len(pivots)


def tail_samples():
    # TR:too-few. Truncate the domain to e_1,...,e_m, testing the constant
    # coordinates and one projection row for each j=1,...,N inside the window.
    tested = 0
    for n in range(2, 7):
        for m in (3, 5):
            for N in range(1, m + 1):
                blocks = []
                for i in range(n):
                    block = []
                    for j in range(m):
                        v = [int(j == l and i in (a, n - 1)) for a in range(n - 1)
                             for l in range(m)]
                        v += [int(i == n - 1 and j == t) for t in range(N)]
                        block.append(v)
                    blocks.append(block)
                cols = sum(blocks, [])
                check(n * m - column_rank(cols) == m - N, "truncated tail dimension")
                for i in range(n):
                    sub = sum(blocks[:i] + blocks[i + 1:], [])
                    check(column_rank(sub) == (n - 1) * m, "proper facet subfamily")
                    tested += 1
                for j in range(m):
                    v = [line[-1] - sum(line[:-1]) for line in zip(*(b[j] for b in blocks))]
                    check((not any(v)) == (j >= N), "tail generator")
    print("Finite tail example: 40 ranks and", tested, "maximal proper subfamilies")


def stars():
    star_samples()
    join_samples()
    tail_samples()


# Part II. Finite consistency checks of signs, transports and estimates.
def transports():
    # tr:evaluate. S3 permutes the three coordinates of the integral module.
    # Simultaneous right multiplication should cancel even before restriction.
    G = list(permutations(range(3)))
    def mul(a, b):
        return tuple(a[x] for x in b)
    def inv(a):
        return tuple(a.index(x) for x in range(3))
    def act(g, m):
        return tuple(m[i] for i in inv(g))
    def f(x):
        g = x[0]
        w = [mul(k, inv(g)) for k in x]
        v = tuple(sum(3**j * a[i] for j, a in enumerate(w)) - i for i in range(3))
        return act(inv(g), v)
    def value(x, r):
        return act(x[r], f(x))
    tuples = reps = faces = 0
    for length in (1, 2, 3):
        for x in product(G, repeat=length):
            tuples += 1
            for h in G:
                y = tuple(mul(g, h) for g in x)
                check(f(y) == act(inv(h), f(x)), "right-equivariant cochain")
                for r in range(length):
                    check(value(y, r) == value(x, r), "representative independence")
                    reps += 1
    for length in (2, 3, 4):
        for x in product(G, repeat=length):
            parts = [x[:i] + x[i+1:] for i in range(length)]
            def alt(rows):
                return tuple(sum((-1)**i * c for i, c in enumerate(a)) for a in zip(*rows))
            df = alt(f(y) for y in parts)
            for r in range(length):
                for s in range(length - 1):
                    d_eval = alt(act(mul(x[r], inv(y[s])), value(y, s)) for y in parts)
                    check(d_eval == act(x[r], df), "sign under face restriction")
                    faces += 1
    print("S3 cochains: tuples", tuples, "right translates with chosen root", reps,
          "signed transports", faces)


def riemann_samples():
    # In the series following the identity g=f''+f', differentiate in x.
    # For t>0 the differential operator on exp(-x) P(x) is 2x(P'-P).
    # Reflected terms have the extra factor exp(-t) and x'=-2x.
    def d(P):
        return [2*(i*P[i]-P[i-1]) for i in range(1,len(P))] + [-2*P[-1]]
    def diff(P):
        return [0] + d(P)
    first = diff([1])
    P = [a+b for a,b in zip(diff(first), first+[0])]
    check(P == [0,-6,4], "Gaussian polynomial")
    Q = [-a-b for a,b in zip(P+[0],diff(P))]
    check(Q == [0,18,-32,8], "reflected cubic")
    # Lower bound exp(3) by a positive partial sum. Use j>=2 and
    # (j+1)/j<=3/2, (j+1)^2-j^2>=5 in the ratio bound.
    a = sum(F(3**i,factorial(i)) for i in range(13))
    head = 36 * 2**8 / a**3
    ratio = F(3,2)**8 / a**5
    check(head < F(6,5) and ratio < F(1,100) and head/(1-ratio) < 2, "tail constants")
    # Evaluate the signed Euler characteristic normalized by V on rational samples.
    samples = 0
    for k, h, j, energy, width in product(range(3, 10), (2, 5, 9), (13, 17, 23), (0, 2, 7), (1, 4)):
        e = F(1, j)
        V = e**2 * (1-h*e)**k
        chi = width*(-h*e)**k - k*energy*(-h*e)**(k-1)
        formula = (width*h**k*e**(k-2) + k*h**(k-1)*e**(k-3)*energy)/(1-h*e)**k
        check((-1)**k * chi / V == formula, "one twist and width normalization")
        samples += 1
    print("Kernel: Gaussian and reflected polynomial coefficients, rational tail bounds;",
          samples, "Euler normalizations")


def second_checks():
    transports()
    riemann_samples()


# Part II. Small faces, the shared edge, local orders, and rectangle factors.
def clustered_faces():
    # TR:state. Four-element faces in a larger block. Work in exact integer ticks.
    n = 40
    unit = 40*n**6
    a, delta, rho = unit//(10*n), unit//n**5, unit//n**6
    check(a*10*n == delta*n**5 == rho*n**6 == unit, "scales")
    face = (1, 2, 9, n)
    states = sorted((n*(j-1)+r, frozenset(u), r) for j in range(1, 5)
                    for u in combinations(face, j) for r in u)

    def score(t, state, domain):
        q, u, r = state
        ja = len(u)*a
        return min(min(t[i]-t[r]+rho, ja-a//4-t[i]+t[r])
                   if i in u else t[i]-t[r]-ja-a//4-q*delta for i in domain)

    offsets = (0, rho-1, rho, rho+1, 3*rho//2-1, 3*rho//2, 3*rho, a//2,
               3*a//4, 5*a//4+delta, 3*a//2, 3*a//2+1, 7*a//4, 5*a//2, 4*a)
    cases = pairs = truncated = 0
    for anchor in face:
        for tail in product(offsets, repeat=3):
            t = dict(zip((i for i in face if i != anchor), tail))
            t[anchor] = 0
            if min(i for i in face if not t[i]) != anchor:
                continue
            cases += 1
            order = sorted(face, key=lambda i: (t[i], i))
            j = 1
            while j < len(face) and t[order[j]] <= j*a + a//2:
                j += 1
            greedy = (n*(j-1)+anchor, frozenset(order[:j]), anchor)
            check(score(t, greedy, face) == rho, "greedy state")
            # Test the largest allowed collar. Test both strict endpoints in offsets.
            eligible = [(s, score(t, s, face)) for s in states]
            eligible = [item for item in eligible if 2*item[1] > -rho]
            for (q,u,r), w in eligible:
                check(w <= rho and t[r] < 2*rho, "root time")
                check(u == frozenset(order[:len(u)]), "time prefix")
                check(all(t[i]-t[r]+q*delta > 0 for i in face), "lags")
                for s in states:
                    if s[0] >= q:
                        break
                    if s[1] <= u:
                        short = score(t, s, u)
                        if 2*short > -rho:
                            check(short == score(t, s, face), "score on prefix")
                            truncated += 1
            for ((qb,ub,rb),_), ((qa,ua,ra),_) in combinations(eligible, 2):
                check(qb < qa and ub <= ua and {ra, rb} <= ub, "two eligible states")
                drop = t[rb]-qb*delta - (t[ra]-qa*delta)
                check(2*drop >= 2*delta-4*rho > delta, "time drop")
                pairs += 1
    check(cases == len(offsets)**4 - (len(offsets)-1)**4 and pairs == truncated > 0,
          "prefix test coverage")
    print("TR:state (n=40):", cases, "time tuples,", pairs, "eligible pairs and prefix scores")


def shared_edge():
    common, end = F(5, 2), F(1, 4)
    check(common+end == F(11, 4), "path thickness")
    allowed = excluded = positive = 0
    dominance = []
    for a, b in product(range(1,6), repeat=2):
        if min(a,b) >= common+end:
            dominance.append((a,b))
        if a+b <= 5:
            check(min(a,b) < common+end, "no direct allowed corner")
            allowed += 1
            continue
        excluded += 1
        room = [max(F(0), k-1-end) for k in (a,b)]
        check(sum(room) >= F(7,2) > common, "positive part inequality")
        shares = [common*x/sum(room) for x in room]
        check(sum(shares) == common, "shared edge recovered")
        if (a,b) == (3,3):
            check(shares == [F(5,4)]*2, "balanced split")
        for k, portion in zip((a,b), shares):
            if portion:
                check(k-1 > portion+end, "strict margin on active factor")
                positive += 1
    check((allowed, excluded) == (10, 15) and dominance == list(product(range(3,6), repeat=2)),
          "two-leaf diagram")
    print("TR:two-leaves:", allowed, "allowed,", excluded, "excluded,",
          positive, "positive portions with strict margin, first dominating pair (3,3)")


def ordinary_orders():
    # TR:excision. Check kernel/cokernel counts and positive-degree parity.
    # Only cyclic modules with a sampled involution are used here.
    invcount = actions = 0
    from math import gcd
    for n in range(2, 61):
        space = set(range(n))
        for a in range(1, n):
            if gcd(n,a) > 1:
                continue
            ker = {x for x in space if (a-1)*x % n == 0}
            im = {(a-1)*x % n for x in space}
            check(len(ker)*len(im) == n, "kernel vs cokernel")
            actions += 1
            if a*a % n != 1:
                continue
            kn = {x for x in space if (a+1)*x % n == 0}
            norm = {(a+1)*x % n for x in space}
            check(im <= kn and norm <= ker, "periodic complex")
            check(F(len(kn),len(im)) == F(len(ker),len(norm)), "odd and even orders")
            if n == 3:
                check(len(ker) == (3 if a == 1 else 1), "trivial vs sign action")
            invcount += 1
    print("Ordinary Euler factors:", actions, "finite cyclic actions,", invcount, "involutions including identity")


def pinned_triangle():
    # cl:149:triangle. Difference in the root width, computed by all six products.
    def determinant(w,x,y,z):
        return w*0*0+x*z*y+y*x*z-y*0*y-x*x*0-w*z*z
    cases = 0
    for m, mass, w, x, y, z in product((1,3,5), (F(1,5),F(7,3)), (-2,0,4),
                                        (1,2,4), (1,3,9), (F(3,4),2,5)):
        chi = m*(determinant(w,x,y,z)-determinant(w-mass,x,y,z))
        check(chi == -m*mass*z*z and chi < 0, "pinned difference")
        cases += 1
    # cl:150:quadrant. Finite-endpoint adjustments and the basic volumes.
    volume = adjustments = 0
    for w, c, p, s, d in product((1,3), (F(1,4),F(3,2)), (2,5,7), (-4,0,3), (1,6)):
        h = s+d
        check(w-s*c+(c*h-w) == c*(h-s) > 0, "adjusted width")
        check(w-p*s*(c/p)+(c/p*p*h-w) == c*(h-s), "lift by log p")
        check(F(w)/(c/p) == p*(F(w)/c), "rescaled basic interval")
        adjustments += 1
    for m, wz, widths, masses in product((1, 4), (1,3), product((1,2,7),repeat=3),
                                         product((F(1,3),F(2,5)),repeat=3)):
        value = expected = m*wz
        for w, c in zip(widths, masses):
            value *= c*(w/c)
            expected *= w
        check(value == expected, "nominal volume")
        volume += 1
    print("Pinned forest:", cases, "signed triangle differences,",
          adjustments, "width/lift tests,", volume, "basic rectangle normalizations")


def window_examples():
    clustered_faces()
    shared_edge()
    ordinary_orders()
    pinned_triangle()


# Part II. Two-interval width bounds and the top-degree simplex formula.
def strip_samples():
    # cl:161 and cl:273:tails. Positive rational widths with different margins.
    paths = strips = 0
    for a, s, extra in product((F(1,7),1,F(9,4)),(F(1,11),1,7),(1,2,9)):
        r = F(a)
        P = int(20*(r+s)/r)+extra
        R = P*r
        h = F(min(r,s))/(200*P)
        check(R > 20*(r+s) and 100*P*h < min(r,s), "small square and shift")
        for m in (1, P):
            check(m*(r+2*h) <= m*2*r, "path thickness")
            check(m*r/2+2*m*h < m*r, "single leaf")
        w, v = r/2, r/20
        for b in (r,(r+R/2)/2,R/2):
            for gap in (0,v/2,v*999/1000):
                B0 = b+gap
                B1 = B0+2*v
                B2 = B1+w
                check(B0 < b+v and B2 < R and B2-b < 3*v+w < 2*w, "two length bounds")
                paths += 1
    # At a given pair total, the permitted low ranges of the leaf exponent are disjoint
    # except for endpoints. Compare lengths with a single interval by a common grid.
    for a, b, h, k, gap in product((-3,0,5),(-4,0,1),range(1,6),range(1,6),range(5)):
        t = a+h+b+k+gap
        first = {x for x in range(2*a,2*(a+h)) if x%2}
        second = {2*t-x for x in range(2*b,2*(b+k)) if x%2}
        check(first.isdisjoint(second) and len(first | second)==h+k, "tail strip")
        strips += 1
    print("Interpolation:", paths, "path-width samples,", strips, "fixed-total strips")


def simplex_euler():
    # Compare the alternating sum of nonempty face contributions with the closed product.
    checks = terms = zeros = 0
    for q in range(4, 8):
        J = frozenset(range(q))
        faces = [(frozenset(f), (-1)**(len(f)-1))
                 for size in range(1,q+1) for f in combinations(range(q),size)]
        b = [i+1 for i in range(q)] + [7,4]  # two axes not in J
        rho, width = F(1,3*q), F(q+1,11)
        factor = rho*width
        for mask in product((0,1),repeat=q):
            h = [b[i]+(2*i+3)*mask[i] for i in range(q)]
            euler = 0
            marginal = [0]*q
            for f,sign in faces:
                coefficient = sign*prod(b[i] for i in range(len(b)) if i not in f)
                weight = 0
                for i in f:
                    value = prod(h[j] for j in f if j != i)
                    weight += value
                    marginal[i] += coefficient*value
                euler += factor * coefficient * weight
                terms += 1
            top = [prod(b[q:])*prod(h[j]-b[j] for j in J if j != i) for i in J]
            check([(-1)**(q-1)*x for x in marginal] == top, "each exceptional coordinate")
            value = factor*sum(top)
            check((-1)**(q-1)*euler == value, "top-degree sign and volume")
            check((value==0) == (mask.count(0) >= 2), "critical widths")
            zeros += value == 0
            checks += 1
    print("Simplex:", checks, "width choices,", terms, "nonempty face terms,", zeros, "zero top lengths")


def strip_and_simplex():
    strip_samples()
    simplex_euler()


# Part II. Exact finite examples of cocycles and cyclic coefficient groups.
def cocycle_examples():
    # f(gk) = f(g) + tau(k) on three free K-orbits. Check BOTH conventions.
    pairs = 0
    for m in (2,3,4,5,6,8,9):
        coords = range(3*m)
        def shift(x,k):
            return x//m*m+(x+k)%m
        for a in range(m):
            vals = [(x % m)*a%m for x in coords]
            def d(x,y):
                return (vals[y]-vals[x])%m
            for x,y,k in product(coords,coords,range(m)):
                check(d(shift(x,k),shift(y,k)) == d(x,y), "invariant difference")
                check(d(x,shift(x,k)) == k*a%m and d(x,shift(x,-k)) == (-k*a)%m,
                      "two evaluation conventions")
                check(d(y,shift(y,1)) == a, "change of primitive")
                pairs += 1
    print("Cocycles:", pairs, "finite simultaneous-translation and sign checks")
    # Repeated-period sums for descent by a Frobenius lift.
    cycles = 0
    for m,e in product(range(1,8),range(1,5)):
        for prime in (2,3,5):
            if m*e>1:
                q = prime**(m*e)-1
                check(next(i for i in range(1,m*e+1) if pow(prime,i,q) == 1) == m*e, "residue degree")
        for period in product(range(m), repeat=e):
            for h in (1,2):
                data = period*(m*h)
                partial = [0]
                for v in data:
                    partial.append((partial[-1]+v)%m)
                check(partial.pop()==0, "cycle closure")
                check(all((partial[(i+1)%len(data)]-partial[i])%m == v for i,v in enumerate(data)),
                      "difference equation")
                cycles += 1
    print("Descent:", cycles, "periodic systems solved with wrap-around")


def cyclic_coefficients():
    count = 0
    for p,m in product((2,3,5,7,11,13,17,19,23,29,31),range(2,101)):
        if m%p == 0:
            continue
        # Obtain the inverse conjugation permutation by direct evaluation.
        inv = {p*i%m:i for i in range(m)}
        phi = [(i*inv[1])%m for i in range(m)]
        check(all(phi[i]*p%m == i for i in range(m)), "inverse conjugation")
        fixed = [x for x in range(m) if phi[x] == x]
        image = {(phi[x]-x)%m for x in range(m)}
        check(image == {((p-1)*x)%m for x in range(m)}, "difference by unit")
        cosets = {frozenset((x+y)%m for y in image) for x in range(m)}
        check(len(fixed)==len(cosets)==gcd(m,p-1), "invariants and coinvariants")
        count += 1
    print("Cyclic coefficients:", count, "coprime pairs; fixed groups and quotients")
    # Dyadic example: real characters and Z[1/2]^* modulo (2^m)-th powers.
    for m in range(1,12):
        n = 2**m
        two = {x for x in range(n) if (2*x)%n == 0}
        old = {x for x in range(2*n) if (2*x)%(2*n) == 0}
        check({x%n for x in old} == {0}, "reduction kills the real characters")
        units = {(s,a) for s in (1,-1) for a in range(n)}
        check(len(two)*n == len(units) == 2**(m+1), "dyadic orders")
    print("Dyadic: 11 successive reductions and order comparisons")


def descent_and_cyclic():
    cocycle_examples()
    cyclic_coefficients()


# Part II. Short-edge recovery. Exact check of the differential operator and bounds.
def tail_operator(d):
    # Apply -partial_t to exp(t/2 - z) P(z), with partial_t z = z/d.
    polys = [[F(1)]]
    for _ in range(4):
        p = polys[-1]
        q = [F(0)]*(len(p)+1)
        for k,v in enumerate(p):
            q[k] -= (F(1,2)+F(k,d))*v
            q[k+1] += v/d
        polys.append(q)
    out = [F(0)]*5
    for power, coeff in ((4,-1),(2,F(5,4)),(0,F(-1,4))):
        for j,value in enumerate(polys[power]):
            out[j] += coeff*value
    check(out[4] == -F(1,d**4), "leading term")
    return out


def short_edge_tail():
    for d in range(1,33):
        tail_operator(d)
    p = tail_operator(1)
    q = [sum(v*comb(j,k)*6**(j-k) for j,v in enumerate(p) if j>=k) for k in range(5)]
    check(q == [-30,F(-313,2),F(-341,4),-16,-1], "shift by six")
    # 12 sin(pi/12) = 3(sqrt(6)-sqrt(2)) gives a strict lower bound on pi.
    a,b = F(2449,1000), F(1415,1000)
    check(a*a<6 and b*b>2 and 3*(a-b)>F(31,10), "inscribed dodecagon")
    t = F(54,100)
    lower = sum(t**j/factorial(j) for j in range(5))
    check((2*F(31,10)*lower)**2>108, "2*pi*exp(0.54)/sqrt(3) > 6")
    # Geometric tail on the positive exponential series gives exp(1.08)<3.
    x = t*2
    upper = sum(x**j/factorial(j) for j in range(7)) + x**7/factorial(7)/(1-x/8)
    check(x==F(108,100) and upper<3 and 3<2**2, "diameter and return-time bounds")
    print("Short edges: 32 leading terms, all five coefficients at d=1, z>6 and 1.08<log(3)<2log(2)")


# Part II. Subdivision margins, Shapiro projection and leading-length terms.
def time_margins():
    left,right = F(195,100),F(211,100)
    span = right-left
    check(left < F(196,100) and 2+F(1,10) < right, "translated times in interior")
    check(span*F(3,5) == F(96,1000)<F(1,10), "two child spans")
    check(span*(2*F(55,100)-1)==F(16,1000), "gap of strict increments")
    check(F(1,2)/3>F(2,100), "log(2)>1/2 by integrating 1/x on [1,2]")
    #  exp(-7*1.95/8) < 1/(1+7*1.95/8).
    check(1/(1+7*left/8)<F(3,8), "backwards step ratio")
    # The relative factor in the thickness estimate is exp(-7u/8):
    # even 1+(-7u/8) exceeds 2 for u in (-2,-1.96).
    check(1+7*F(196,100)/8>2, "covers a fixed thickness once exp(-t/8)>=C")
    print("Subdivisions: translated times, spans 0.096, gap 0.016, return times and geometric tail")


def shapiro_examples():
    # A non-normal index 3 subgroup in S3, acting on a single distinguished letter.
    G = list(permutations(range(3)))
    H = [p for p in G if p[0]==0]
    K = [p for p in G if p[1]==1]
    def mul(g,h):
        return tuple(g[i] for i in h)
    def inv(g):
        return tuple(g.index(i) for i in range(3))
    def act(g,v):
        return tuple(v[i] for i in inv(g))
    def rel(g,h):
        return mul(g,inv(h))
    check(len(H)==2 and H!=K and len(G)==6, "subgroups")
    # f(x,y) = x^{-1} a(x y^{-1}), so f(xk,yk)=k^{-1}f(x,y).
    def f(x,y):
        v = tuple(2+3*i for i in rel(x,y))
        return act(inv(x),v)
    trials = 0
    for g,h,t in product(H,H,G):
        x,y = mul(g,t),mul(h,t)
        check(rel(x,y)==rel(g,h), "unchanged relative colors")
        check(f(x,y)==act(inv(t),f(g,h)), "equivariance")
        check(act(t,f(x,y))[0]==f(g,h)[0], "local and global components")
        check(act(x,f(x,y))[0]==act(t,f(x,y))[0], "projection of root evaluation")
        point = inv(t)[0]
        lhs = {mul(mul(t,k),inv(t)) for k in K if k[point]==point}
        rhs = set(H) & {mul(mul(t,k),inv(t)) for k in K}
        check(lhs==rhs, "translated stabilizer")
        trials += 1
    assignments = 0
    for x,y,z,letter in product(G,G,G,range(3)):
        i,j,k = x[letter],y[letter],z[letter]
        check(rel(x,y)[j]==i and rel(y,z)[k]==j and rel(x,z)[k]==i, "assigned cosets")
        check(mul(rel(x,y),rel(y,z))==rel(x,z), "triangle identity")
        assignments += 1
    print("Shapiro:", trials, "right-translation and projection tests,", assignments, "assigned triples")


def top_length_examples():
    tests = 0
    for size,c,places,mult in product(range(1,9),(1,2,5),(2,3,7),(1,2,4)):
        # Length units normalized by log(#M), with a fixed passive factor.
        axes = tuple(range(size))
        def coeff(J,root):
            return root*mult*prod(2+i for i in J[1:])*prod(i+1 for i in axes if i not in J)
        a = coeff(axes,1)
        facets = [axes[:i]+axes[i+1:] for i in axes] if size>=2 else []
        total = sum(coeff(J,places) for J in facets)
        X = (c*total)//a+1
        slope = a*X**(size-1)-(c*total*X**(size-2) if facets else 0)
        def model(t):
            top = a*X**(size-1)*t
            incoming = sum(coeff(J,places)*X**(len(J)-1)*(c*t+17) for J in facets)
            return top-incoming-23
        check(slope>0 and model(41)-model(11)==30*slope,"top and facet terms")
        tests+=1
    print("Top comparison:", tests, "positive slope checks in the linear models")


def range_and_projections():
    time_margins()
    shapiro_examples()
    top_length_examples()


# Part III. Finite samples for grids, gaps of graphs and reduction.
def grid_projections():
    # Membership in the sum of the first row and first column is equivalent
    # to vanishing of the bottom-right projection, for commuting grid projections.
    count = 0
    for m in (2,3,4,5,6,8):
        for a,b,c,d in product(range(m),repeat=4):
            u = (a,b,c,d)
            row = (a,b,0,0)
            col = (a,0,c,0)
            corner = (a,0,0,0)
            rem = tuple((x-y-z+w)%m for x,y,z,w in zip(u,row,col,corner))
            check(rem==(0,0,0,d),"inclusion-exclusion")
            check((rem==(0,0,0,0)) == (u==(a,b,c,0)), "row or column")
            count+=1
    print("Grids:",count,"row and column decompositions over six coefficient rings")


def graph_gaps():
    # Graphs of linear maps F_2^d -> F_2^d and their intersections in a product.
    def dim(group):
        n = len(group)
        check(n>0 and (n & (n-1))==0,"subspace size")
        return n.bit_length()-1
    def add(p,q):
        return (p[0]^q[0],p[1]^q[1])
    def value(cols,x):
        y = 0
        for j,c in enumerate(cols):
            if (x>>j)&1:
                y ^= c
        return y
    totals=0
    for d in (1,2,3):
        group = range(2**d)
        maps = [tuple(value(cols,x) for x in group) for cols in product(group,repeat=d)]
        graphs = [set(enumerate(f)) for f in maps]
        selected = list(range(len(maps))) if d<3 else [0,1,9,64,83,132,273,381,511]
        for i,j in product(selected,range(len(maps))):
            f,g = maps[i],maps[j]
            common = graphs[i]&graphs[j]
            joint = {add(p,q) for p,q in product(graphs[i],graphs[j])}
            diff = {f[x]^g[x] for x in group}
            check({p[0] for p in common} == {x for x in group if f[x]==g[x]}, "kernel projection")
            check(dim(joint)-dim(common)==2*dim(diff),"gap = twice rank of difference")
            invariant = all((g[x],g[f[x]]) in graphs[i] for x in group)
            commutes = all(f[g[x]]==g[f[x]] for x in group)
            check(invariant==commutes,"parallel preservation")
            totals+=1
    print("Graph gaps:",totals,"pairs with intersection, sum, rank and commutation checked")


def division_by_prime():
    count = 0
    for p in (2,3,5,7,11,13,17,19):
        for n in range(1,10):
            m = p**n
            if m>50000:
                break
            graph = {(p*y%m,y) for y in range(m)}
            projected = {x for x,y in graph}
            kernel = {y for x,y in graph if x==0}
            check(len(graph)==m and len(kernel)==p and len(projected)*p==m,"two indices")
            check((projected=={0}) == (n==1), "projection mod p")

            # Log lengths in units of log(p); determine both exponents by counting.
            def exponent(t):
                k = 0
                while t>1 and t%p==0:
                    t//=p
                    k+=1
                check(t==1,"prime power")
                return k
            check(F(exponent(len(kernel)),exponent(m)) == F(1,n) ==
                  F(exponent(m//len(projected)),exponent(m)),"normalized lengths")
            count+=1
    print("Prime division:",count,"reductions; both lengths normalized to 1/n")


def grids_and_graphs():
    grid_projections()
    graph_gaps()
    division_by_prime()


# Part III. Filtration by digit blocks, with and without a partial last block.
def digit_blocks():
    trials = blocks = tails = strict = 0
    for p,n in [(2,k) for k in range(2,9)]+[(3,k) for k in range(2,6)]+[(5,2),(5,3)]:
        m = p**n
        def exponent(t):
            k = 0
            while t>1 and t%p==0:
                t//=p
                k+=1
            check(t==1, "power of the coefficient prime")
            return k
        def gap(h,j):
            return exponent(len(h))+exponent(len(j))-2*exponent(len(h&j))
        for slope in (0,1,p-1,p,2*p+1):
            H = {(x,slope*x%m) for x in range(m)}
            # Perturb slope, restrict the domain, or allow a vertical kernel.
            for r in sorted({0,n//2,n-1}):
                J1 = {(x,(slope+p**r)*x%m) for x in range(m)}
                J2 = {(x,y) for x,y in H if x%p**r==0}
                J3 = {(x,(y+k*m//p)%m) for x,y in J1 for k in range(p)}
                for J in (J1,J2,J3):
                    total = gap(H,J)
                    for j in range(1,n+1):
                        full = []
                        tail = 0
                        for a in range(0,n,j):
                            step = p**a
                            size = p**min(j,n-a)
                            def induced(X):
                                return {((x//step)%size,(y//step)%size) for x,y in X
                                        if x%step==0 and y%step==0}
                            h,g = induced(H),induced(J)
                            check(induced(H&J)<=h&g, "intersection on the subquotient")
                            check(h == {(x,slope*x%size) for x in range(size)}, "graph on digit block")
                            diff = gap(h,g)
                            if a+j<=n:
                                full.append(diff)
                                blocks+=1
                            else:
                                tail = diff
                                tails+=1
                        check(len(full)==n//j, "number of full quotients")
                        check(sum(full)+tail<=total, "sum of unnormalized gaps")
                        check(min(full)<=F(sum(full),len(full))<=F(total,n//j), "least block")
                        trials+=1
                        strict+=sum(full)+tail<total
    check(strict>0 and tails>0, "strict and partial cases represented")
    print("Digit recovery:",trials,"filtrations,",blocks,"full blocks,",tails,"tails,",strict,"strict bounds")


# Finite algebra and quadrature samples for boxes, restrictions and relative phases.
# The full matrix below is an auxiliary polynomial, not an Euler formula for
# cyclic uncut diagrams. The finite partition check does not test smoothness.
#
def box_samples():
    samples = cycles = eps = 0
    for n in range(1,7):
        perms = [(p,(-1)**sum(i<j and p[i]>p[j] for i in range(n) for j in range(n)))
                 for p in permutations(range(n))]
        for seed in range(4):
            for k in range(0,n+1):
                pins = range(k)
                free = tuple(range(k,n))
                w = [(2*i+seed)%7-3 for i in range(n)]
                masses = [(i+2*seed)%3+1 for i in pins]
                # The remaining free graph is a forest. Edges through a pinned
                # axis may lie on cycles and have arbitrary fixed weights.
                e = [[0]*n for i in range(n)]
                for i in range(n):
                    for j in range(i+1,n):
                        if i<k or (j==i+1 and (i+seed)%4):
                            e[i][j] = e[j][i] = (2*i+j+seed)%3+1
                if k and any(e[i][j]*e[j][0]*e[0][i] for i in range(1,n) for j in range(i+1,n)):
                    cycles+=1
                def match(fs):
                    if not fs:
                        return 1
                    i,tail = fs[0],fs[1:]
                    return w[i]*match(tail)-sum(e[i][j]**2*match(tuple(x for x in tail if x!=j))
                                               for j in tail if e[i][j])
                mixed = 0
                for mask in range(1<<k):
                    a = [r[:] for r in e]
                    for i in range(n):
                        a[i][i] = w[i]-(masses[i] if (mask>>i)&1 else 0)
                    mixed+=(-1)**mask.bit_count()*sum(s*prod(a[i][p[i]] for i in range(n))
                                                       for p,s in perms)
                check(mixed==prod(masses)*match(free), "mixed pin difference")
                samples+=1
    for w,t,h in product(range(-6,7),range(-6,7),range(6)):
        w,t,h = F(w,3),F(t,3),F(h,2)
        for m in (F(1,7),F(5),F(0)):
            gap = m*abs(max(0,w+h)-max(0,t+h))
            check(gap<=m*abs(w-t), "positive part after common increment")
            eps+=1
    print("Box polynomials:",samples,"differences,",cycles,"with cycles,",eps,"width bounds")


def phase_samples():
    count = orbits = guards = 0
    for ell,d in product(range(1,7),range(1,5)):
        b = F(5,3)
        # Integer time sampling. Normalization uses overlap of all translates.
        beta = {x:(2*ell+1-abs(x))**2 for x in range(-2*ell,2*ell+1)}
        totals = [sum(v for x,v in beta.items() if x%ell==r) for r in range(ell)]
        B = {x:F(v,totals[x%ell]) for x,v in beta.items()}
        values = [[F((t*3+g*5+d)%11,4) for g in range(5)] for t in range(ell)]
        s = max(max(row) for row in values)
        mean = sum(map(sum,values),F(0))/(5*ell)
        for tau1,tau2 in ((-3,0),(0,5),(2*ell,3*ell),(4*ell+1,5*ell+2)):
            masses = [F(0),F(0)]
            for t,g in product(range(ell),range(5)):
                val = values[t][g]
                cost = F(0)
                support = []
                for i,(delay,f) in enumerate(((tau1,val),(tau2,s-val))):
                    orbit = [(x+delay,f*u/ell) for x,u in B.items() if (x+delay)%ell==t]
                    z = sum(a for _,a in orbit)
                    check(d*z==F(d,ell)*f,"phase orbit sum")
                    masses[i]+=z/5
                    # Use 2^t as a rational model of a positive delay weight;
                    # test cancellation with its exact reciprocal.
                    for h,a in orbit:
                        if not a:
                            continue
                        scale = F(2)**h
                        reversed_similarity = F(ell,d)/scale
                        cost+=d*reversed_similarity*(scale*a)
                        support.append(1/scale)
                    orbits+=1
                worst = max(support,default=0)
                pin_cost = d*b/ell*F(ell,d)*worst
                check(cost==s and cost+pin_cost<=s+b*worst,"summed guard")
                guards+=1
            check(masses==[mean,s-mean],"period mean and complement")
            excess = b*F(2)**(2*ell-min(tau1,tau2))
            check(s+excess-masses[1]==masses[0]+excess,"common upper twist mass")
            count+=1
    print("Phase partitions:",count,"pairs,",orbits,"orbit sums,",guards,"guard bounds")


# Finite samples for line restrictions, projector ranks and interpolation boxes.
def line_examples():
    def rank(cols):
        pivots = {}
        for col in cols:
            col = list(col)
            while any(col):
                p = next(i for i,x in enumerate(col) if x)
                if p not in pivots:
                    pivots[p] = [F(x,col[p]) for x in col]
                    break
                col = [x-col[p]*y for x,y in zip(col,pivots[p])]
        return len(pivots)
    count = shifts = 0
    for b in (2,3,4):
        gates = range(1,3*b+1)
        def images(w,at=0,power=0):
            return [[F(x)**j * F(x-at)**power for x in gates] for j in range(w)]
        # Polynomial representatives of dimension w. The two other primes
        # are modelled by distinct points outside the set of gate locations.
        for w in range(1,b):
            x,y = [images(b,a,w-b) for a in (0,-1)]
            d = images(w)
            check(rank(x)+rank(y)-rank(x+y)==rank(d)==w,"intersection dimension")
            check(rank(x+d)==rank(y+d)==b,"both images contain the line")
            count+=1
        for w in range(b+1,3*b,1):
            if w%2:
                continue
            x,y = [images(w//2,a,w//2) for a in (0,-1)]
            check(rank(x+y)==rank(x+y+images(w))==w,"sum of vanishing spaces")
            count+=1
    for d in range(1,7):
        for e in range(1,d):
            for t,s in ((-2,3),(1,-5),(6,2),(0,1)):
                for i in range(d,d+5):
                    # Expand by repeated multiplication, in increasing powers of Z-t.
                    a = [1]
                    for _ in range(i):
                        a = [(t-s)*x+y for x,y in zip(a+[0],[0]+a)]
                    check(a==[comb(i,j)*(t-s)**(i-j) for j in range(i+1)],"Taylor change")
                    for j in range(e):
                        check(a[j]%(t-s)**(d-e)==0,"finite-place divisibility")
                        shifts+=1
    print("Gate models:",count,"line identities,",shifts,"Taylor coefficients")


def bit_examples():
    def span(rows):
        s={0}
        for x in rows:
            s |= {x^y for y in s}
        return s
    def dim(xs):
        return len(xs).bit_length()-1
    count=shifts=strict=0
    for d in (1,2,3):
        ident = [1<<i for i in range(d)]
        matrices=[]
        for a in product(range(1<<d),repeat=d):
            def apply(row):
                out=0
                for i,x in enumerate(a):
                    if row>>i&1:
                        out^=x
                return out
            if all(apply(x)==x for x in a):
                matrices.append(a)
        for a,b in product(matrices,repeat=2):
            comp = lambda x:[v^e for v,e in zip(x,ident)]
            r = [span(comp(a)),span(a)]
            t = [span(comp(a)+comp(b)),span(a+b)]
            diff = span([x^y for x,y in zip(a,b)])
            check(diff<=t[0]&t[1], "difference on both bits")
            check(sum(map(dim,r))==d and r[0]&r[1]=={0},"one-table partition")
            for j in range(d+1):
                u = [t[0],span(list(t[1])+ident[:j])]
                excess = sum(map(dim,u))-d
                check(dim(diff)<=dim(u[0]&u[1])==excess,"common output bound")
                check(sum(dim(u[i])-dim(r[i]) for i in (0,1))==excess,"quotient dimension")
                strict+=dim(diff)<excess
                count+=1
    for d,c in product(range(1,13),range(14)):
        # Pole transition on a slot of duration d discards its bottom c entries.
        rows = [(1<<j) for j in range(c,d)]
        check(dim(span(rows))==max(d-c,0) and d-len(rows)==min(c,d),"slot shift kernel")
        shifts+=1
    check(strict>0,"strict bound represented")
    print("Bit projections:",count,"rank bounds,",strict,"strict,",shifts,"slot shifts")


def box_rounding():
    bins = side = q = 0
    for m in range(3,65):
        for S in (F(3,2),F(2),F(7,3),F(9,2),F(6)):
            for r in (4,5,6,9,12):
                H=r*S
                a,k=ceil(S),ceil(H)
                if k>=m:
                    continue
                kept=[y for y in range(m) if y+a-1<min(m,(y//k+1)*k)]
                u=1-F(len(kept),m)
                check(0<=u<=F(2*(a-1),k)<=2*S/H<=F(1,2),"short last bin")
                check(u/(1-u)<=4*S/H,"bound -log(1-u) by u/(1-u)")
                for y in kept:
                    check(all((x+y)//k==y//k and x+y<m for x in range(a)),"bin start shared")
                    bins+=1
        for S,M in product((F(1,3),F(1),F(8,5),F(15,2),F(37)), repeat=2):
            a,h=ceil(S),ceil(M)
            diffs = {(x-y+h-1)%m for x in range(a) for y in range(h)}
            check(len(diffs)==min(a+h-1,m),"difference alphabet")
            check(F(len(diffs),min(h,m))<=1+F(a-1,h)<=1+S/M,"box ratios")
            q+=1
    for T in (16,17,24,32,63,128):
        for S in (F(3,2),F(10,3),F(T*T-1),F(T*T),F(5*T*T+1,2),F(T**4)):
            a,h=1+floor(S/T**2),1+floor(S/T)
            check((S<T*T and a==1) or (S>=T*T and F(a,h)<=F(2,T)),"correction ratio")
            check(sum(floor(S/(T*2**j)) for j in range(40))<=2*S/T,"successive radii")
            side+=1
    print("Interpolation boxes:",bins,"retained digits,",q,"quotient alphabets,",side,"doubling bounds")


# Finite rational polynomial examples in section 31.
def hermite_samples():
    def choose(x,k):
        return comb(x,k) if x>=0 else (-1)**k*comb(k-x-1,k)
    def jet(v,t,N):
        # Horner expansion at t+X, independent of the binomial sum below.
        ans=[0]*N
        for a in reversed(v):
            ans=[t*x+y for x,y in zip(ans,[a]+ans[:-1])]
        return ans
    def column(i,t,j0,N,w):
        a=[0]*(w+1)
        for j in range(j0,j0+N):
            v=sum((-1)**(r-j+j0)*choose(i-j0,r)*comb(r,j-j0) for r in range(j-j0,N))
            a[j]=F(t)**(i-j)*v
        return a
    def apply(cols,x):
        return [sum(a*b for a,b in zip(row,x) if a and b) for row in zip(*cols)]
    a=column(3,1,0,2,4)
    check(a==[-2,3,0,0,0],"w=2, k=2 projection at 1")
    rest=[u-v for u,v in zip([0,0,0,1,0],a)]
    check(rest==[2,-3,0,1,0] and jet(rest,1,2)==[0,0],"remainder (Z-1)^2 (Z+2)")
    counts=columns=negative=0
    for t in (-3,F(1,2),1,2):
        for w in range(1,9):
            for j0 in range(w+1):
                for N in range(1,w+2-j0):
                    rows=[column(i,t,j0,N,w) for i in range(w+1)]
                    for i,c in enumerate(rows):
                        basis=[int(k==i) for k in range(w+1)]
                        check(jet(c,t,N)==jet(basis,t,N),"jet agreement")
                        check(not any(c[:j0]+c[j0+N:]),"endpoints at zero and infinity")
                        check(apply(rows,c)==c,"idempotence")
                        columns+=1
                        negative+=int(i<j0)
                    counts+=1
    print("Polynomial interpolation:",counts,"tables,",columns,"columns,",negative,"negative exponents")


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    for file, expected in (
        ("original/0759/build/main.tex", "1365ce044c69c6e21c1a6bf1f04b5b98850cac75a5b281a5fb5262a23d38b27a"),
        ("translated/0759/main.tex", "b430b57ddbd440077f4acea751218329d7ca08589318a70ae14828ab1fe166c3"),
    ):
        check(sha256((root/file).read_bytes()).hexdigest()==expected,file)
    finite()
    stars()
    second_checks()
    window_examples()
    strip_and_simplex()
    descent_and_cyclic()
    short_edge_tail()
    range_and_projections()
    grids_and_graphs()
    digit_blocks()
    box_samples()
    phase_samples()
    line_examples()
    bit_examples()
    box_rounding()
    hermite_samples()

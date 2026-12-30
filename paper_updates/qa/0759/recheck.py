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


# Integral triangular changes of basis, flags and grid bounds in section 32.
def triangular_windows():
    def valuation(u,p):
        check(u!=0, "zero in valuation")
        r=0
        while not u%p:
            u//=p
            r+=1
        return r
    def mul(f,g):
        h={}
        for (a,b),c in f.items():
            for (x,y),v in g.items():
                k=(a+x,b+y)
                h[k]=h.get(k,0)+c*v
        return {k:v for k,v in h.items() if v}
    cols=entries=0
    for w,d,e in product((1,2,3),(2,3),(1,2)):
        # The x weight is w, the y weight is one.
        A={(d,0):-1,(1,1):2,(0,w*d):1,(0,0):3}
        B={(0,e):1,(0,0):-2}
        for H in (5,9,13):
            domain=[(x,y) for x in range(H//w+1) for y in range(H+1-w*x)]
            basis={}
            for x,y in domain:
                a,i=divmod(x,d)
                b,j=divmod(y,e)
                f={(i,j):1}
                for g in [A]*a+[B]*b:
                    f=mul(f,g)
                check(max(f)==(x,y) and abs(f[x,y])==1,"lexicographic leading term")
                check(all(w*u+v<=w*x+y for u,v in f),"triangular support")
                basis[x,y]=f
                cols+=1
            for p in (2,3,5):
                mod=p**3
                # Perform integral back substitution on every monomial, then multiply back.
                for k in domain:
                    work={k:1}
                    coords={}
                    for i in reversed(domain):
                        c=work.get(i,0)*basis[i][i] % mod
                        if c:
                            coords[i]=c
                            for h,v in basis[i].items():
                                work[h]=(work.get(h,0)-c*v)%mod
                    check(not any(work.values()),"triangular elimination")
                    out={}
                    for (x,y),v in coords.items():
                        check(x<=k[0] and w*x+y<=w*k[0]+k[1],"inverse filtration")
                        for h,c in basis[x,y].items():
                            out[h]=(out.get(h,0)+v*c)%mod
                    check({i:j for i,j in out.items() if j}=={k:1},"inverse in window")
                    entries+=1
    tests=0
    for p in (2,3,5):
        for D in (1,2,3):
            for x,y in product(range(7),repeat=2):
                a=F(x,3)+F(y,2)
                for n in range(-1,3*D+2):
                    t=F(n,3)
                    required=max(0,min(D,-((a-t)//1)))
                    # Image of the weighted valuation bound versus the sum of two flags.
                    for c in range(p**D):
                        score=D if c==0 else valuation(c,p)
                        bound=c==0 or score+a>=t
                        # For s+r=t, the most restrictive case with r>a has s<t-a.
                        flag=all(r<=a or score>=t-r for r in (a,a+F(1,12),t,t-D))
                        check(bound==(score>=required)==(flag or c==0),"flag sum on a residue")
                    tests+=1
    grids=0
    for p in (2,3,5,7):
        for M,N,R in product(range(1,p+1),range(1,13),(1,2,3)):
            # Product with roots cycling through the M different residues.
            f=[1]
            for k in range(N):
                r=k%M
                f=[u-r*v for u,v in zip([0]+f,f+[0])]
            check(f[-1]==1,"normalised Gauss size")
            orders=[]
            for r in range(M):
                c=[sum(f[k]*comb(k,j)*r**(k-j) for k in range(j,N+1)) for j in range(N+1)]
                first=next(i for i,x in enumerate(c) if x%p)
                exponent=min(valuation(x,p)+R*j for j,x in enumerate(c) if x)
                check(exponent<=R*first,"Taylor value bound")
                orders.append(first)
            check(sum(orders)==N and min(orders)*M<=N,"sum of multiplicities")
            grids+=1
    print("Triangular bases:",cols,"integral columns,",entries,"inverse images,",tests,"flag tests,",grids,"grids")


# Parallel interpolation, total orders and graph remainders in section 33.
def phase_projection_examples():
    counts=taylor=0
    for p,m,s in product((2,3,5),(1,2,3),(1,2,3,4)):
        mod=p**m
        n=p*s
        # Solve Hermite's system for every input L^j at once over Z/(p^m).
        def entry(k,i,b):
            return comb(k,b)*i**(k-b) %mod if k>=b else 0
        rows=[]
        for i,b in product(range(p),range(s)):
            rows.append([entry(k,i,b) for k in range(n)]+[i*entry(k,i,b)%mod for k in range(s)])
        for k in range(n):
            h=next(j for j in range(k,n) if rows[j][k]%p)
            rows[k],rows[h]=rows[h],rows[k]
            v=pow(rows[k][k],-1,mod)
            rows[k]=[x*v%mod for x in rows[k]]
            for j in range(n):
                if j!=k:
                    v=rows[j][k]
                    rows[j]=[(x-v*y)%mod for x,y in zip(rows[j],rows[k])]
        for j in range(s):
            a=[row[n+j] for row in rows]
            for i in range(p):
                # Expand Y(L)-iL^j at L=i+u(z-c)-t for two units u.
                a[j]-=i
                for u in (1,mod-1):
                    for ell in range(s+1):
                        coeff=[sum(a[k]*comb(k,ell)*comb(k-ell,r)*(-1)**ell*
                                   u**r*i**(k-r-ell) for k in range(r+ell,n))%mod
                               for r in range(n-ell)]
                        check(not any(coeff[:s-ell]),"vanishing after t projection")
                        for h in (0,1,3):
                            shifted=[0]*h+coeff
                            check(not any(shifted[:s-ell+h]),"additional z divisibility")
                            check(len(shifted)+ell-1<=n-1+h,"total degree")
                        taylor+=1
                a[j]+=i
            counts+=1
    squares=0
    for q,r in product((2,3,4,5,7,8,9),range(1,8)):
        # Finite boundary counts need not be equal. Check the linear error explicitly.
        upper=lambda d:sum(x+y>=d for x,y in product(range(d),repeat=2))
        diff=upper(q*r)-q*q*upper(r)
        check(diff==q*r*(q-1)//2,"finite diagonal boundary")
        check(2*diff<=q*q*r,"boundary versus square")
        squares+=1
    roots=graphs=0
    for p,k in product((2,3,5,7),range(7)):
        M=p**k
        vals=[(p**(i-1)*(p-1), F(1,p**(i-1)*(p-1))) for i in range(1,k+1)]
        check(sum(h for h,x in vals)==M-1 and sum(h*x for h,x in vals)==k,"cyclotomic sum")
        for e in range(k+1):
            for D,s in product((F(1,4),1,2),(F(1,3),1,3)):
                check(F(s*(k+1-e)-D,k+1)==F(s)-F(D+e*s,k+1),"deleted root bound")
                roots+=1
    for a,w,d in product((-1,0,2),range(1,11),range(1,6)):
        # T=z^N-u, F_a=T+(u-a). Reduce F_a^w mod T^d in ordinary polynomials.
        for j in range(min(d,w+1)):
            c=[comb(w,j)*comb(w-j,i)*(-a)**(w-j-i) for i in range(w-j+1)]
            for r in range(max(0,w-d)):
                check(sum(c[t]*comb(t,r)*a**(t-r) for t in range(r,len(c)))==0,"graph jet")
            check(c[-1]==comb(w,j),"top binomial factor")
            graphs+=1
    print("Parallel interpolation:",counts,"columns,",taylor,"Taylor coefficients,",squares,"square counts")
    print("Power order:",roots,"deletion estimates,",graphs,"graph expansions")


# Witt lifts over the prime field and a discrete model of the two time projectors in section 34.
def scalar_window_examples():
    lifts=powers=times=0
    for p in (2,3,5,7):
        for m in range(1,5):
            M=p**m
            # Find each Teichmuller lift independently by lifting a residue one digit at a time.
            def rep(a):
                for j in range(1,m):
                    step=p**j
                    opts=[v for v in range(a,a+step*p,step) if (v**p-v)%(step*p)==0]
                    check(len(opts)==1,"unique lift of x^p=x")
                    a=opts[0]
                return a
            reps=[rep(a) for a in range(p)]
            seen=set()
            for X in product(range(p),repeat=m):
                value=sum(p**i*reps[x] for i,x in enumerate(X))%M
                seen.add(value)
                for k,h in product((m,m+1),(-1,0,2)):
                    # In F_p all inverse Frobenius iterates are the identity.
                    z=sum(p**i*pow(x+p*(h+i),p**(k-i),M) for i,x in enumerate(X))%M
                    check(value==z,"independent high ghost")
                    lifts+=1
            check(len(seen)==M,"Teichmuller coordinates cover the prime field Witt quotient")
            for i,x,c in product(range(1,m+1),range(2*p),(-2,-1,1,2)):
                check(((x+c*p**i)**p-x**p)%p**(i+1)==0,"filtration gain under p-th power")
                powers+=1
        # lambda=p, h=A/p, s=B/p. Each layer of the shift module has unit width.
        for D,A,B in product(range(1,11),range(2,p+1),range(1,p+1)):
            full=set(range(D))
            ge=full.copy()
            le=full.copy()
            for n in range(1,D+2):
                long=D+n*p
                tail=set(range(n*B,long))
                # Pull back and only then shorten. In the other order embed in the longer interval.
                pre={x for x in range(long) if x+n*A in tail or x+n*A>=long}
                image={x+n*A for x in range(-n*B,D) if x+n*A<D}
                ge&=pre
                le&=image
            check(ge==(full if A>=B else set()),"upper time event")
            check(le==(full if A<=B else set()),"lower time event")
            times+=1
    print("Witt over the prime field:",lifts,"ghost lifts,",powers,"filtration steps,",times,"pairs of time projectors")


# Matched exponents, substitutions and separation on finite samples in sections 35 and 36.
def matched_powers_examples():
    exponents=tests=terms=0
    for p,b in product((2,3,5),range(1,3)):
        k=p**b
        for f in range(2*b,2*b+5):
            for i in range(b,f-b+1):
                table=[u*p**i+v for u,v in product(range(k),repeat=2)]
                check(len(set(table))==k*k and max(table)<p**f,"matched exponent separation")
                exponents+=len(table)
                tests+=1
    # Compare every input monomial. Expand the U,V form first, then substitute
    # U=YS-XR and V=R-S independently using integer polynomial arithmetic.
    for H,(X,Y) in product(range(7),((0,1),(2,5),(5,2),(7,7),(-1,4))):
        total=0
        for a in range(H+1):
            for b in range(H-a+1):
                h=a+b
                f=[0]*(h+1)
                for i,j in product(range(a+1),range(b+1)):
                    v=i+j
                    u=h-v
                    z=comb(a,i)*X**i*comb(b,j)*Y**j
                    for l,t in product(range(u+1),range(v+1)):
                        f[l+t]+=z*comb(u,l)*Y**l*(-X)**(u-l)*comb(v,t)*(-1)**t
                coeff=[v*(Y-X)**(H-h) for v in f]
                check(coeff==[int(r==a)*(Y-X)**H for r in range(h+1)],"recovered coefficient")
                total+=1
            terms+=H+1-a
        check(total==comb(H+2,2),"columns per pair")
    rates=0
    for p in (2,3,5,7):
        for j in range(5):
            N=p**j
            for x,y in product(range(p),repeat=2):
                check((pow(y,N,p)-pow(x,N,p)-pow(y-x,N,p))%p==0,"p-power difference")
                rates+=1
    sep=matched=0
    for p in (2,3,5):
        for i in range(-2,3):
            for hx,hy in product([F(t,p) for t in range(2,p+1)],repeat=2):
                exact=hx/(hy*F(p)**i)
                for factor in (F(2,3),F(1),F(7,6)):
                    delay=exact*factor
                    a,b=sorted([hx,delay*hy*F(p)**i])
                    check((a==b)==(factor==1),"phase factor equality")
                    if a==b:
                        matched+=1
                        continue
                    for T,C in product((1,4,9),(1,3)):
                        H=F(p,p-1)
                        while H*(b-a)<=T+2*C:
                            H*=p
                        middle=(a*H+T+b*H)/2
                        check(a*H+C<middle-T<middle<b*H-C,"separating window")
                        sep+=1
    print("Matched powers:",exponents,"distinct degrees across",tests,"grids,",terms,"recovered columns,",rates,"Frobenius tests")
    print("Phase comparison:",matched,"equal rates,",sep,"strict window separations")


# Finite truncated boxes, atoms and the cyclotomic integral in sections 37 and 38.
def finite_pinned_boxes():
    count=trials=0
    for p in (2,3,5):
        for m in range(1,5):
            M=p**m
            for i in range(m+1):
                kernel={x for x in range(M) if x*p**i%M==0}
                image={x*p**(m-i)%M for x in range(M)}
                check(kernel==image,"periodic coefficient complex")
                count+=1
    for lengths in product(range(1,6),repeat=3):
        box=set(product(*(range(n) for n in lengths)))
        for i,N in enumerate(lengths):
            def translate(x,n):
                return x[:i]+(x[i]+n,)+x[i+1:]
            for j in range(N+1):
                a={translate(x,j) for x in box}&box
                b={translate(x,N-j) for x in box}&box
                check(b=={x for x in box if translate(x,j) not in box},"kernel equals complementary image")
                check(box-a=={x for x in box if x[i]<j},"cokernel is the initial strip")
                for k in set(range(3))-{i}:
                    cut={x for x in box if x[k]<min(lengths[k],2)}
                    check(cut&a=={translate(x,j) for x in cut}&box,"shortening the other axis")
                trials+=1
    print("Pinned boxes:",count,"periodic coefficient checks,",trials,"shift and shortening checks")


def atom_integral():
    cases=points=changes=factors=0
    for p in (2,3,5,7):
        d0=F(p,p-1)
        for n in range(1,7):
            mod=p**n
            mass=0
            degree=0
            for u in range(1,mod):
                if not u%p:
                    continue
                delta=u-1
                power=1
                while delta and not delta%p:
                    power*=p
                    delta//=p
                a=F(mod) if not delta else min(mod,d0*power)
                mass+=a
                degree+=1
            # Haar average on a finite multiplicative quotient. The cap is attained
            # throughout the final fibre u=1 mod p^n.
            check(degree==(p-1)*p**(n-1),"unit classes")
            check(mass/(d0*degree)==n+F(p-2,p-1),"normalized capped integral")
            points+=degree
            cases+=1
        for i in range(1,p):
            check(comb(p,i)%p==0,"p-fold factor replacement")
            if i==1:
                check(-comb(p,i)%p**2!=0,"mixed term survives mod p^2")
            factors+=1
        for d,r,t,j in product(range(-2,3),repeat=4):
            s=F(p)**j
            old=s*F(p)**(-d)*d0
            newdegree=r+d-t
            newmesh=F(p)**(-t)*s
            newmass=newmesh*F(p)**(-newdegree)*d0
            check(newmass==old*F(p)**(-r),"change of representatives")
            changes+=1
    print("Cyclotomic integral:",points,"unit classes in",cases,"averages,",factors,"mixed terms,",changes,"chart changes")


# Finite compatible towers, Kummer lattices and products at cyclotomic legs, sections 39 to 41.
def finite_tower_lengths():
    cases=0
    for p in (2,3,5):
        def vp(a):
            t=0
            while a and a%p==0:
                t+=1
                a//=p
            return t
        for n in range(1,5):
            for a in range(min(p**n,25)):
                for b in (0,p,2*p+1):
                    m=p**n
                    image={(a*i%m,b*i%m) for i in range(m)}
                    for j in range(1,n+1):
                        r=p**j
                        smaller={(x%r,y%r) for x,y in image}
                        dim=n-min([n]+[vp(c) for c in (a,b) if c])
                        dj=j-min([j]+[vp(c) for c in (a,b) if c])
                        check(len(image)==p**dim and len(smaller)==p**dj,"compatible image length")
                        check(F(dj,j)<=F(n,j)*F(dim,n),"normalized rank reduction")
                        cases+=1
    print(f"Compatible towers: {cases} rank bounds on cyclic sources")


def finite_lattice_steps():
    steps=0
    for u in (2,3,6):
        for p in (2,3,5):
            d=u-1
            for j in range(3):
                v=u**(p**j)
                step=sum(v**k for k in range(p))
                nxt=v**p-1
                check(step*d==nxt,"geometric sum in a Tate coordinate")
                check(F(step,nxt)==F(1,d) and nxt%d==0,"two lattice inclusions")
                for a,b in product(range(-3,4),repeat=2):
                    old=(F(a,d),b)
                    new=(F(a*step,nxt),b)
                    from_next=(F(step*a,nxt),step*b)
                    check(old==new and from_next==(F(a,d),step*b),"step inclusion in both directions")
                    check(F(a,nxt)*d==F(a,step),"only Tate coordinate changes")
                    steps+=1
                d=nxt
    print(f"Frequency steps: {steps} two-coordinate lattice calculations")


def finite_leg_products():
    # Compute every integer coefficient of prod(V-U^a), reducing U modulo Phi_{p^l}(U).
    def expanded_block(p,m,units):
        h=m//p
        d=m-h
        columns=[[0]*m for _ in range(d+1)]
        columns[0][0]=1
        for i,a in enumerate(units):
            fresh=[[0]*m for _ in range(d+1)]
            for j in range(i+1):
                for k,c in enumerate(columns[j]):
                    fresh[j+1][k]+=c
                    fresh[j][(k+a)%m]-=c
            columns=fresh
        for j,col in enumerate(columns):
            for k in range(d,m):
                for r in range(p-1):
                    col[k-d+r*h]-=col[k]
            want=int(j%h==0)
            check(col[:d]==[want]+[0]*(d-1),"cyclotomic block remainder")
        return (d+1)*d
    count=tests=0
    for p in (2,3,5,7,11,13):
        for ell in range(1,6):
            m=p**ell
            d=m-m//p
            if d>20:
                break
            units=[x for x in range(m) if x%p]
            check(len(units)==d,"degree at a cyclotomic leg")
            for k in range(d):
                rot=units[k:]+units[:k]
                for block in (rot,[pow(a,-1,m) for a in rot]):
                    tests+=expanded_block(p,m,block)
                    count+=1
    print(f"Cyclotomic legs: {count} consecutive or inverse-exponent blocks, {tests} integer coefficients")


# Sample circle weights, transport matrices and subdivision ceilings in section 42.
def finite_circle_estimates():
    terms=weights=0
    for p in (2,3,5,7):
        for t in (F(1,5),F(1,2),F(4,5)):
            s=(1+(p-1)*t)/(p*p)
            alpha=s*p/(p-1)
            check(alpha<F(1,p-1)<p*alpha and 1+alpha-p*alpha>0,"circle avoids both leg endpoints")
            for n,m in product(range(4),range(3)):
                N=p**(n+m)
                if N>800:
                    continue
                bound=min(j+s*F(p)**(m-j) for j in range(n+m+1))
                for i in range(1,N+1):
                    def order(u):
                        a=0
                        while u%p==0:
                            a+=1
                            u//=p
                        return a
                    j=n+m-order(i)
                    v=order(comb(N,i))
                    check(v>=j and i>=p**(n+m-j),"binomial valuation estimate")
                    check(v+i*s/p**n>=bound,"circle error lower bound")
                    terms+=1
            for m in range(19):
                # Beyond j=m+1 the first term alone exceeds the value at j=m.
                minimum=min(j+s*F(p)**(m-j) for j in range(m+2))
                check(minimum>=min(F(m,2),s*p**(m//2)),"two ranges of j")
                weights+=1
    print(f"Circle estimates: {terms} binomial terms and {weights} two-range lower bounds")


def finite_transport_entries():
    samples=0
    for x,y,k,chi in product((F(1,3),F(2,5),F(7,2)),(F(3,4),F(5,2)),range(-7,8),(1,2,3,4)):
        t=chi*x/y
        u=k*x
        for a,b in product((0,1,-2), repeat=2):
            ordinary=(chi*a/y+k*b,b)
            moved=(t*a+u*b,b)
            check((moved[0]/x,moved[1])==ordinary,"lattice coordinates")
            inverse=(moved[0]/t-u*moved[1]/t,moved[1])
            check(inverse==(a,b),"inverse frame")
            samples+=1
    print(f"Tate/Kummer transport: {samples} forward and inverse vector checks")


def finite_atom_ceilings():
    count=equal=0
    for mass0,n,atom,frac in product(range(10),range(5),range(1,5),range(1,10)):
        mass=F(mass0,9)
        edge=mass*n/4
        step=F(atom,37)
        r=F(frac,10)
        left=ceil(edge/step)
        right=ceil(r*mass/step)+ceil((1-r)*mass/step)
        check(left<=right and 0<=right*step-mass<2*step,"combined atom budget")
        count+=1
        equal+=left==right
    print(f"Measurable subdivisions: {count} ceiling inequalities, {equal} equalities")


# Averaging the graded widths, prime bounds and aligned cutoff choices in section 43.
def finite_mean_twists():
    # Normalization Lambda=1, on the 4-vertex path with integral off-diagonal entries.
    def value(w):
        return (prod(w)-4*w[2]*w[3]-9*w[0]*w[3]-16*w[0]*w[1]+64)
    averaged=rects=paths=0
    for c in (F(2,5),F(11,6),F(8,3)):
        for initial in ((0,-1,1,2),(-1,1,0,-5),(5,0,2,7)):
            for signs in product((-1,1), repeat=4):
                widths=tuple((w,w+h*c) for w,h in zip(initial,signs))
                total=0
                for w in product(*widths):
                    rows=((w[0],2,0,0),(2,w[1],3,0),(0,3,w[2],4),(0,0,4,w[3]))
                    d=sum((-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])*
                          prod(row[j] for row,j in zip(rows,perm)) for perm in permutations(range(4)))
                    check(d==value(w),"forest graded determinant")
                    paths+=1
                    total+=d
                means=tuple(sum(pair)/2 for pair in widths)
                check(total==16*value(means),"averaging before Euler length")
                averaged+=1
        for v,b0 in product((F(1,2),F(5,7),F(8)),range(1,8)):
            # Work in units of log(p).
            chi0=(c/2)*v/(b0*b0)
            chi1=(-c/2)*v/(b0*b0)
            check(chi0+chi1==0 and chi0==-chi1==c*v/(2*b0*b0)>0,"zero mean example")
            rects+=1
    print(f"Mean widths: {paths} graded determinants, {averaged} means, {rects} zero-mean rectangles")


def finite_rounded_frequencies():
    def up(x,p):
        r=F(1)
        while r<x:
            r*=p
        while r>=p*x:
            r/=p
        check(r/p < x <= r,"rounded frequency")
        return r
    count=0
    for p,d,x,y,h in product((2,3,5),range(-3,4),range(1,9),range(1,9),range(1,6)):
        a,b=F(x,4),F(y,7)*F(p)**(-d)
        bound=F(h,9)
        for dest,src in ((a,b),(b,a)):
            if dest>=max(src,bound):
                Q=up(dest,p)
                check(Q>=max(up(src,p),bound),"aligned frequency dominance")
                check(up(F(p)**d*dest,p)==F(p)**d*Q,"Weil degree shift")
                count+=1
    print(f"Edge transport: {count} aligned frequency inequalities in both directions")


def finite_duration_bounds():
    count=ends=0
    # Express span in units of log(ell) and the duration in units of b log(ell).
    for n,a in product(range(1,49),range(12)):
        s=F(n,12)
        times=[t+F(a,12) for t in range(6) if 0<t+F(a,12)<s]
        check(len(times)<=ceil(s),"strict interior count")
        for good,eta in ((True,0),(False,0),(False,1)):
            duration=(0 if good else 1) if s<=1 else ceil(s)+eta
            check(duration<=s+1+eta,"linear pole bound")
            if s==1:
                check(duration==int(not good),"endpoint at log(ell)")
                ends+=1
            count+=1
    print(f"Pole durations: {count} finite cases, {ends} exactly at the cutoff")


# Hermite interpolation, two moments and arc selectors in section 44. Exact arithmetic in Q[z]/(z^4+1).
def finite_cyclotomic_interpolation():
    def scalar(r):
        return (F(r),0,0,0)
    zero,one=scalar(0),scalar(1)
    def root(j):
        j%=8
        return tuple(int(i==j)-int(i+4==j) for i in range(4))
    def add(a,b):
        return tuple(x+y for x,y in zip(a,b))
    def neg(a):
        return tuple(-x for x in a)
    def mul(a,b):
        c=[0]*4
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:
                        if i+j<4:
                            c[i+j]+=x*y
                        else:
                            c[i+j-4]-=x*y
        return tuple(c)
    def inverse(a):
        u=one
        for s in (3,5,7):
            b=zero
            for j,x in enumerate(a):
                b=add(b,mul(scalar(x),root(j*s)))
            u=mul(u,b)
        norm=mul(u,a)
        check(norm[0] and not any(norm[1:]),"nonzero field norm")
        res=mul(u,scalar(F(1,norm[0])))
        check(mul(a,res)==one,"cyclotomic inverse")
        return res
    def times_linear(poly,j):
        b=[zero]+poly
        for k,x in enumerate(poly):
            b[k]=add(b[k],neg(mul(x,root(j))))
        return b
    def polynomial(ks,omit):
        a=[one]
        for j,k in enumerate(ks):
            if j!=omit:
                for _ in range(k):
                    a=times_linear(a,j)
        return a
    def shifted(a,j,m):
        # Coefficients after X=z^j+T, before rescaling T=z^j y/8.
        row=[zero]*m
        for k in range(m):
            for r in range(k,len(a)):
                row[k]=add(row[k],mul(a[r],mul(scalar(comb(r,k)),root(j*(r-k)))))
        return row
    def read(a,ks):
        return [mul(y,mul(root(j*k),scalar(F(1,8**k))))
                for j,m in enumerate(ks) for k,y in enumerate(shifted(a,j,m))]
    columns=coeffs=0
    for mask in (0,3,5,6,7):
        ks=[2+(2*((j&mask).bit_count()%2)-1 if mask else 0) for j in range(8)]
        check(sum(ks)==16 and sum(j*(k-2) for j,k in enumerate(ks))==0,"two block moments")
        full=polynomial(ks,-1)
        check(read(full,ks)==[zero]*16 and full[-1]==one,"kernel line")
        for j,m in enumerate(ks):
            q=polynomial(ks,j)
            h=shifted(q,j,m)
            inv=[inverse(h[0])]
            for k in range(1,m):
                c=zero
                for a in range(1,k+1):
                    c=add(c,mul(h[a],inv[k-a]))
                inv.append(neg(mul(inv[0],c)))
            for b in range(m):
                # T(X) times the principal part for the single datum y^b.
                z=[zero]*16
                term=q
                for k in range(m):
                    if k>=b:
                        c=mul(inv[k-b],mul(scalar(8**b),root(-j*b)))
                        for i,h0 in enumerate(term):
                            z[i]=add(z[i],mul(c,h0))
                    term=times_linear(term,j)
                want=[zero]*16
                want[sum(ks[:j])+b]=one
                check(read(z,ks)==want,"Hermite right inverse")
                columns+=1
                coeffs+=len(z)*4
    print(f"Cyclotomic Hermite: {columns} inverse columns, {coeffs} rational coordinates, 5 kernel polynomials")


def finite_parity_selectors():
    tested=0
    parity=lambda j,m:(j&m).bit_count()%2
    selectors=(3,5,6,7)
    for m in selectors:
        for bit in (0,1):
            group=[j for j in range(8) if parity(j,m)==bit]
            check(len(group)==4 and sum(group)==14,"Prouhet positions")
            check(all(sum(parity(j,k) for j in group)==2 for k in (1,2,4)),"balanced digits")
    for blocks in range(1,9):
        for h,j in product(range(blocks),range(8)):
            positions=[(a,k) for a,k in product(range(blocks),range(8))
                       if all(parity(k,m)==parity(j,m) for m in selectors)
                       and (parity(k,3)^(a!=h))==parity(j,3)]
            check(positions==[(h,j)],"five selectors")
            tested+=1
    print(f"Prouhet selectors: 8 balanced sides, {tested} singleton intersections")


# Short-range grid displacements and digit truncations in section 45.
def finite_grid_displacements():
    cases=wraps=zero=0
    for R in (1,2,4,7):
        B=100*R
        n=8*B
        def center(a):
            return (a+B//2)%B-B//2
        def near_pairs(s,a):
            for i,k in product((0,1,n//2,n-1),range(-R-1,R+2)):
                if abs(s*k+a)>s*R:
                    continue
                j=(i+k)%n
                check(center(j-i)==k,"centered representative at wraparound")
                yield i,j
        for i,j in near_pairs(2,1):
            first=1+2*center(j-i)
            s=abs(first)
            check(s%2 and 1<=s<=2*B,"first displacement")
            for a in range(s):
                if gcd(a,s)!=1:
                    continue
                for i2,j2 in near_pairs(s,a):
                    second=a+s*center(j2-i2)
                    check(gcd(first,second)==1,"second displacement")
                    b=next(t for t in range(s) if (1-t*second)%s==0)
                    c=(1-b*second)//first
                    check(c*first+b*second==1 and max(abs(c),abs(b))<=5*B*B,"small multipliers")
                    raw1=2*j+1-2*i
                    raw2=s*j2+a-s*i2
                    check((c*raw1+b*raw2-1)%n==0,"two shifted grids")
                    wraps+=raw1!=first or raw2!=second
                    zero+=s==1 and a==0
                    cases+=1
    print(f"Shifted grids: {cases} near pairs, {wraps} wraps, {zero} zero offsets at s=1")


def finite_weight_truncations():
    samples=0
    for q,s,n in product((3,5,11),(1,2,7), (8,16,24)):
        for j in range(n*q):
            block=j//q
            reconstructed=sum((2**k)*((block>>k)&1) for k in range(n.bit_length()))
            for a in range(s):
                exact=s*j+a
                truncated=s*(j%q)+a
                check(exact-truncated==s*q*reconstructed,"removed integer weights")
                check(0<=truncated<s*q,"truncation bound")
                samples+=1
    for k in range(2,10):
        # Two independently retained fractions, each at least 1-1/k^2.
        lost=(1-(1-F(1,k*k))**2)**k
        check(lost<=(F(2,k*k))**k,"discarded tensor fraction")
    print(f"Mask weights: {samples} integer truncations and 8 tensor bounds")


# Truncated polynomial identities and interval margins in sections 46 to 48.
def finite_shift_commutators():
    steps=divisions=constants=0
    for p,m in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1)):
        R=p**m
        for d in range(p*R+1):
            want=0
            if d%p==0:
                k=d//p
                want=(-1)**(R-k)*comb(R,k)
            check(((-1)**(p*R-d)*comb(p*R,d)-want)%R==0,"T_(pr) to T_r")
            steps+=1
        for s in range(2,10):
            for n in (s+R-1,s+R,s+R+3):
                # In (Z/p^m)[X]/X^s divide Y^n by (Y-X)^R, not assuming the result.
                a={(n,0):1}
                for j in reversed(range(R,n+1)):
                    for t in range(s):
                        q=a.get((j,t),0)
                        for k in range(min(R+1,s-t)):
                            pos=(j-k,t+k)
                            a[pos]=(a.get(pos,0)-q*(-1)**k*comb(R,k))%R
                check(not any(a.values()),"zero remainder on a long spectator")
                divisions+=1
            # H is a finite matrix. Form (Y-X)^R explicitly by iterating Y-X on each vector.
            H=[[((i+1)*(j+2)+int(i==j))%R for j in range(s)] for i in range(s)]
            def times_h(v):
                return [sum(x*y for x,y in zip(row,v))%R for row in H]
            def jet(v):
                poly=[v]
                for _ in range(R):
                    fresh=[[0]*s for _ in range(len(poly)+1)]
                    for j,row in enumerate(poly):
                        for i,x in enumerate(row):
                            fresh[j+1][i]+=x
                            if i+1<s:
                                fresh[j][i+1]-=x
                    poly=fresh
                return poly
            for j in range(s):
                v=[int(i==j) for i in range(s)]
                left=[times_h(q) for q in jet(v)]
                right=jet(times_h(v))
                check(all((a-b)%R==0 for a,b in zip(left[-1],right[-1])),"top coefficient")
                first=times_h(([0]*R+v)[:s])
                second=([0]*R+times_h(v))[:s]
                for a,b,x,y in zip(left[0],right[0],first,second):
                    check((a-b-(-1)**R*(x-y))%R==0,"constant commutator coefficient")
                    constants+=1
    print(f"Polynomial shifts: {steps} coefficient congruences, {divisions} divisions, {constants} constant terms")


def finite_leg_intervals():
    tests=0
    for a,delta in product((F(1,3),F(2,5),F(3)),(F(1,7),F(1,3),F(2,5))):
        for p,r in product((2,3,7,11),range(1,5)):
            width=delta*a*r/8
            right=(p-delta)*a
            check(width+right<=p*a and width<delta*a,"first band and excluded interval")
            check(a-width>=0 and right+width<=p*a,"first rewrite")
            tests+=1
            K=F(2*p+1,3)
            Aend=a/2+(ceil(2*K)+1)*a/2
            check(a/2-width>=a/4 and K*a+width<=Aend,"second rewrite")
            check((1-delta)*a+width<a,"second gap")
            tests+=1
        check(F(11,10)*a+a/10==a+a/5 and a-a/10==F(9,10)*a,"third band")
        tests+=1
    print(f"Leg cutoff: {tests} interpolation and shift margins")


def finite_seam_margins():
    tests=0
    for b,s,r,d,k in product((F(1,2),F(7,5),F(3)),range(1,9),range(6),range(1,6),range(4)):
        e=F(3*s*r,100)
        mx=F(k*s,30)
        t=F(s,4)
        L=s+e
        check(mx+e<=t and 2*t<=L<=2*s,"propagated guards")
        box=L*d/b**2
        w=F(11*s,6)
        contact=d*w/b**2-d*(w-s)/b**2
        check(box-contact==e*d/b**2,"kernel of seam restriction")
        tests+=1
    print(f"Seam transfer: {tests} guard and normalized kernel calculations")


# Block shifts, scalar products and exact prefix correction in section 49.
def continuation_blocks():
    rho=F(11,10)
    x=F(315,100)
    check((x//rho%3,x//1%3)==(2,0),"shift labels at 3.15")
    check((max(2*rho,3),min(3*rho,4))==(3,F(33,10)),"intersection at 3.15")
    rows=endpoints=nontrivial=0
    for n,B in product(range(1,8),(2,3)):
        T=B/(1-1/rho)
        c=[rho**k for k in reversed(range(n))]
        s=181
        def banned(p):
            return {q%(n+1) for a in c if (q:=p//(T*a))>0}
        for i,a in enumerate(c):
            check(B*sum(c[i:])<=T*a,"tail bound for the error")
            for r in range(1,ceil(s/(T*a))):
                p=T*a*r
                check(p//(T*a)==r and (p-F(1,100))//(T*a)==r-1,"half-open endpoint")
                check(len(banned(p))<=n,"residue left over at boundary")
                endpoints+=1
        # A row is multiplied from the left. Two variable coefficients
        # per step give test matrices whose order matters.
        steps=[]
        for i,a in enumerate(c):
            scale=T*a
            shifts=[ceil(a),int(B*a)]
            steps.append([[(p-d,(-1)**(i+k)*(1+(p+k)%2),p//scale,(p-d)//scale)
                          for k,d in enumerate(shifts) if p>=d] for p in range(s)])
        for x in range(s):
            j=next(k for k in range(n+1) if k not in banned(x))
            nontrivial+=int(j>0)
            row={x:1}
            for g in reversed(steps):
                old=row.copy()
                for p,v in old.items():
                    if v:
                        for q,w,_,_ in g[p]:
                            row[q]=row.get(q,0)-w*v
            for g in steps:
                # Solving on each diagonal block by descending substitution
                # evaluates the finite geometric inverse for that block.
                for p in range(x,-1,-1):
                    if v:=row.get(p,0):
                        for q,w,r,t in g[p]:
                            if (r-j)//(n+1)==(t-j)//(n+1):
                                row[q]=row.get(q,0)+v*w
            check({p:v for p,v in row.items() if v}=={x:1},"row of sum P M Q")
            rows+=1
    check(nontrivial>0,"exercise nonzero shift")
    print(f"Block shifts: {rows} identity rows ({nontrivial} nonzero shifts), {endpoints} endpoints")


def continuation_prefix():
    cases=0
    for a,b,u,v,e,f,g in product((-1,0,1),repeat=7):
        # The prefix projection takes the first two coordinates. The
        # inclusion into the prefix is u -> (0,u), and j(x,y)=(x,y,ax+by).
        def split(x,y):
            return (x,y,a*x+b*y)
        def sub(x,y):
            return tuple(a-b for a,b in zip(x,y))
        w=(0,u,v)
        Eu=(e*u,f*u,g*u)
        approx=sub(Eu,split(e*u,(f-1)*u))
        check(approx[:2]==w[:2],"exact prefix")
        err=sub(Eu,w)
        check(sub(approx,w)==sub(err,split(*err[:2])),"corrected error")
        value=(0,u,(g-a*e-b*(f-1))*u)
        check(approx==value,"tail factor")
        check(sub((e*value[1],f*value[1],g*value[1]),split(e*value[1],(f-1)*value[1]))==value,
              "idempotence on the extended slot")
        cases+=1
    print(f"Prefix correction: {cases} integral tail, idempotence and error identities")


# Rank identities and integer recurrences of section 50, with exact small matrices.
def compare_projection_products():
    def scale(t,A):
        return tuple(tuple(t*x for x in r) for r in A)
    def add(A,B):
        return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(A,B))
    def sub(A,B):
        return add(A,scale(-1,B))
    def mul(A,B):
        return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*B)) for r in A)
    I=((1,0),(0,1))
    def step(P,Q):
        return add(mul(P,Q),mul(mul(P,sub(I,Q)),P))
    exact=updates=0
    for x,y in product(range(-12,13),repeat=2):
        P=((1,x),(0,0))
        Q=((1,y),(0,0))
        check(mul(P,Q)==Q and mul(Q,P)==P and step(P,Q)==Q,"common image")
        exact+=1
    for entries in product(range(-1,2),repeat=4):
        for ds in ((2,3,5),(3,2,6),(5,4,2),(6,6,3)):
            R=(entries[:2],entries[2:])
            Q=scale(0,I)
            A=Q
            a=1
            B=sub(Q,I)
            for D in ds:
                R=(R[1],(R[0][1]+1,R[0][0]-2))
                P=scale(F(1,D),R)
                Qnext=step(P,Q)
                diff=mul(add(I,mul(P,sub(I,Q))),sub(P,I))
                check(sub(Qnext,I)==diff,"right factor of Q-1")
                increment=sub(scale(D,mul(sub(R,scale(D,I)),A)),mul(mul(R,B),R))
                a*=D**2
                check(scale(a,sub(Qnext,Q))==increment,"cleared increment identity")
                A=scale(a,Qnext)
                B=sub(A,scale(a,I))
                check(all(x.denominator==1 for r in A+B for x in r),"denominators")
                Q=Qnext
                check(scale(a*a,sub(mul(Q,Q),Q))==mul(B,A),"cleared square identity")
                updates+=1
    print(f"Approximate projections: {exact} common images, {updates} exact recurrence steps")


def compare_primary_quotients():
    cases=kernels=0
    for p,n in product((2,3,5,7),range(1,5)):
        m=p**n
        for a in (1,2,3,4,5,6,7,8,12,35,72,75):
            u=a
            while u%p==0:
                u//=p
            target=m*(a//u)
            check((a*m)%target==0,"well-defined between levels")
            # In (Z/m)^2 take the summand generated by (1,2). The
            # induced quotient coordinate is y-2x. Use all representatives
            # (0,y), and check their translates (1,y+2).
            images=set()
            for y in range(m):
                rep=a*y%target
                check((a*(y+2)-2*a)%target==rep,"quotient coordinate")
                images.add(rep)
            check(len(images)==m,"coefficient inclusion at higher level")
            kernel=sum(1 for y in range(m) if a*y%m==0)
            check(kernel==gcd(a,m),"multiplication kernel order")
            cases+=1
            kernels+=m
        check(sum(1 for y in range(m) if 2*y%m==0)==(2 if p==2 else 1),"opening congruence")
    print(f"Prime-power levels: {cases} injections, {kernels} residue classes tested")


# Exact checks for the pole bounds and choices of depth in section 51.
def arc_depth_tests():
    poles=levels=contractions=0
    for p,c,ratio in product((2,3,5,7,11,13),range(1,30),(F(1,9),F(1,4),F(1,2),F(1),F(2))):
        # ratio stands for exp(-t_i). Cancel the common positive log p.
        if ratio>c:
            continue
        Q=1
        while Q*ratio<c:
            Q*=p
        check(Q*ratio<p*c and Q*ratio>=c,"minimal power")
        for a in range(1,8):
            check(a*ratio*Q/(p-1)<=F(a*c*p,p-1),"iterated pole allowance")
            poles+=1
    for s,C in product((F(1,4),F(2,3),F(1),F(9,4),F(13,4),F(5)),(0,2,7,15,81)):
        alpha=min(F(1),s)/2
        for N in (2**k for k in range(15)):
            if N*min(F(1),s)<2*C:
                continue
            check(s*N-C>=alpha*N,"unselected arc")
            if s>3:
                check(s*N-C>=2*N,"selected arc")
            levels+=1
    for eps,h in product((F(1,5),F(1,6),F(1,10),F(1,100),F(1,10000)),
                         (F(0),F(1,8),F(19,3),F(10**6),F(10**30))):
        limit=eps/(1-eps)
        check(limit<2*eps,"strict contraction limit")
        y=h
        for k in range(80):
            y=eps*(1+y)
            check(y-limit==(h-limit)*eps**(k+1),"common affine bound")
            contractions+=1
            if y<=2*eps:
                break
        check(y<=2*eps,"finite number of iterations")
    print(f"Arc tests: {poles} pole estimates, {levels} depth levels, {contractions} contractions")


# Elementary divisors, simultaneous diagrams and kernel subdiagrams in section 52.
def elementary_from_lengths():
    checks=groups=0
    for b in range(5):
        last=b+3
        for seed in range(36):
            # A free summand in two consecutive degrees has zero Euler sum.
            ranks=[0]*(last+1)
            for j in range(1,last):
                k=(seed+j*j)%4
                ranks[j]+=k
                ranks[j+1]+=k
            torsion=[[]]+[[1+(seed*q+j*j)%7 for q in range(1,(seed+2*j)%6+1)]
                          for j in range(1,last+1)]+[[]]
            h=[]
            for j in range(last+1):
                h.append([ranks[j]*m+sum(min(m,t) for t in torsion[j]+torsion[j+1]) for m in range(10)])
            for m in range(10):
                check(sum((-1)**j*row[m] for j,row in enumerate(h))==0,"Euler sum")
            recovered=[row[9]-row[8] for row in h[:last]]
            recovered.append(-sum((-1)**(j+last)*x
                                  for j,x in enumerate(recovered)))
            check(recovered==ranks,"Euler recovery of last rank")
            for j in range(1,last+1):
                for t in range(1,9):
                    mult=sum((-1)**(j-1-i)*(2*h[i][t]-h[i][t-1]-h[i][t+1]) for i in range(j))
                    check(mult==torsion[j].count(t),"elementary divisor count")
                    checks+=1
            groups+=1
    print(f"Section lengths: {groups} rank lists and {checks} elementary multiplicities")


def diagram_morphisms():
    # An arrow of cyclic groups is (source order, target order, image of 1).
    def maps(u,v):
        return tuple(x for x in range(v) if x*u%v==0)
    diagrams=[(u,v,x) for u,v in product(range(1,7),repeat=2) for x in maps(u,v)]
    def count(T,H,mono):
        u,v,x=T
        s,t,y=H
        return sum(1 for a in maps(u,s) for b in maps(v,t)
                   if (a*y-b*x)%t==0 and (not mono or (s//gcd(a,s)==u and t//gcd(b,t)==v)))
    tests=terms=0
    histories={}
    for H in diagrams:
        signature=[]
        for T in diagrams:
            u,v,x=T
            total=count(T,H,False)
            signature.append(total)
            # Quotient orders d,e label the subgroup at each vertex uniquely.
            parts=[(d,e,x%e) for d in range(1,u+1) if not u%d for e in range(1,v+1)
                   if not v%e and (x*d)%e==0]
            check(total==sum(count(A,H,True) for A in parts),"kernel subdiagrams")
            tests+=1
            terms+=len(parts)
        other=histories.setdefault(tuple(signature),H)
        check(count(H,other,True)>0 and count(other,H,True)>0,"simultaneous isomorphism")
    print(f"Diagrams: {tests} morphism counts, {terms} kernel terms, {len(histories)} signatures")


# Mapping-cone signs and ascent/descent in small direct sums (section 52).
def shifted_fiber_signs():
    tests=0
    def cone(d_x,f_x,d_y,z,d_z):
        return (d_x,f_x-d_y+z,d_z)
    def section(x,fx):
        return x,0,-fx
    def flip(x,y):
        return x,-y
    for dx,dy,dz,fx,df,scalar in product(range(-2,3),repeat=6):
        # C has differential (dx,fx-dy+z,dz), with f(dx)=d(fx).
        check(cone(dx,fx,0,-fx,-df)==section(dx,df),"cone section")
        check(cone(0,df,df+dz,dz,0)==(0,0,0),"cone square")
        check(-section(dx,fx)[2]==fx,"localization projection")
        check(flip(-dx,fx+dy)==(-dx,-fx-dy),"shifted fiber sign")
        check((-1)**((scalar+1)%2)*dx==-((-1)**(scalar%2))*dx,
              "adjacent signs")
        tests+=1
    print(f"Shifted fibers: {tests} sign specializations")


def adjacent_lengths():
    levels=filters=0
    for e in range(1,8):
        for p in (2,3):
            for j in range(e+3):
                m=p**min(e,j)
                n=p**min(e,j+1)
                # Quotient of a cyclic group: upward map is multiplication
                # by p. In the torsion kernel tower the downward map is p.
                up={p*x%n for x in range(m)}
                down={(p*x%n)//(n//m) for x in range(n)}
                check(m//len(up)==(p if e<=j else 1),"point kernel")
                check(m//len(down)==(p if e<=j else 1),"torsion cokernel")
                check(len({x%m for x in range(n)})==m,"surjective reduction")
                check(len({(n//m)*x%n for x in range(m)})==m,"injective inclusion")
                check(all((p*x%n)%m==p*x%m for x in range(m)),"point composite")
                check(all((p*(n//m)*x%n)//(n//m)==p*x%m for x in range(m)),"torsion composite")
                levels+=1
    for a,b,r in product(range(1,6),range(1,6),range(4)):
        def length(j):
            return r*j+min(a,j)+min(b,j)
        for j in range(1,9):
            delta=length(j+1)-length(j)
            check(delta==r+(a>j)+(b>j),"plateau criterion")
            check(2*length(j)-length(j+1)-length(j-1)==(a==j)+(b==j),"multiplicity sum")
            filters+=1
    print(f"Adjacent maps: {levels} levels and {filters} length differences")


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    for file, expected in (
        ("original/0759/build/main.tex", "1365ce044c69c6e21c1a6bf1f04b5b98850cac75a5b281a5fb5262a23d38b27a"),
        ("translated/0759/main.tex", "734d958e609b718d796afbb20e7ff51aa5941f6d170be2dafa400649f55ebde1"),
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
    triangular_windows()
    phase_projection_examples()
    scalar_window_examples()
    matched_powers_examples()
    finite_pinned_boxes()
    atom_integral()
    finite_tower_lengths()
    finite_lattice_steps()
    finite_leg_products()
    finite_circle_estimates()
    finite_transport_entries()
    finite_atom_ceilings()
    finite_mean_twists()
    finite_rounded_frequencies()
    finite_duration_bounds()
    finite_cyclotomic_interpolation()
    finite_parity_selectors()
    finite_grid_displacements()
    finite_weight_truncations()
    finite_shift_commutators()
    finite_leg_intervals()
    finite_seam_margins()
    continuation_blocks()
    continuation_prefix()
    compare_projection_products()
    compare_primary_quotients()
    arc_depth_tests()
    elementary_from_lengths()
    diagram_morphisms()
    shifted_fiber_signs()
    adjacent_lengths()

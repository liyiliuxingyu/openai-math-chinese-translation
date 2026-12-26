"""第 301 篇若干有限模型与初等不等式复算，不作为一般证明的验证。"""
from fractions import Fraction as F
from itertools import product, combinations
from math import floor, ceil, gcd, lcm, comb, isqrt
from collections import Counter


def short_progressions():
    """直接按第 1 节的定义计数，保留公差为正及右端点取等的情况。"""
    def free(n, k, r):
        tests = [range(a, a + k*d, d) for a in range(n)
                 for d in range(1, n+1) if a + (k-1)*d < n]
        return sum(not any(len({x[t] for t in seq}) == 1 for seq in tests)
                   for x in product(range(r), repeat=n))

    for k in range(1, 10):
        assert free(k-1, k, 1) == 1 and free(k, k, 1) == 0
    for r in range(1, 6):
        assert free(0, 1, r) == 1 and free(1, 1, r) == 0
        assert free(r, 2, r) > 0 and free(r+1, 2, r) == 0
    assert (free(8, 3, 2), free(9, 3, 2)) == (6, 0)
    print('第 1 节核对三组边界情形。长度 8 和 9 的二染色中，避免单色三项等差数列者各 6、0 种。')


def mesh():
    """引理 2.1–2.5。伸缩与估值用整数，指数网格用十进制 60 位。"""
    from decimal import Decimal as D, localcontext
    def primes(n):
        return [i for i in range(2,n+1) if all(i%j for j in range(2,isqrt(i)+1))]
    count = powers = intervals = 0
    for k in range(9, 83):
        n = k*k
        d = 2   # ceil(k**(1/10)) on this range
        assert (d-1)**10 < k <= d**10
        m = isqrt(k-1)+1
        assert d*d < 2*m < k
        lam = 1
        for ell in primes(d*d):
            f = ell
            while f*ell <= 2*m:
                f *= ell
            lam *= f
        for h in range(1, 2*m+1):
            for t in range(-h, h+1):
                s = F(t*lam,h).denominator
                assert s == h//gcd(h,t*lam)
                assert (s == 1 or s > d*d) and all(s%ell for ell in primes(d*d))
                count += 1
        if k <= 22:
            u = comb(2*n,n)
            assert u*(2*n+1) >= 4**n > (2*n)**k * (2*n+1)
            assert any(u%ell == 0 and ell > k for ell in primes(2*n))
            for ell in primes(2*n):
                a, v = ell, 0
                while a <= 2*n:
                    v += 2*n//a - 2*(n//a)
                    a *= ell
                assert u%ell**v == 0 and u%ell**(v+1) != 0 and ell**v <= 2*n
                powers += 1
    with localcontext() as ctx:
        ctx.prec = 60
        for k,q in [(9,11),(16,17),(23,29)]:
            h = D(1)/(k*k)
            alpha = D(1)/(q**3)
            R = (1 + 1/(2*alpha)).ln()
            m = ceil(R*k*k)
            t = R/m
            assert h/2 <= t <= h
            e = t.exp()
            b = alpha
            for j in range(m):
                v = e*b
                w = v-b
                assert h*v/4 <= w <= 2*h*b and 2*h*v <= 2*h
                assert b-2*w >= b/2 and h*b/8 >= w/16
                b = v
                intervals += 1
            assert abs(b-alpha-D('0.5')) < D('1e-50')
            assert 3*16+1 == 49
            eta = F(1, 1000*d)
            assert 16/eta+4 == 16000*d+4 <= 16004*d
    print('第 2 节复算',count,'组分母、',powers,'个二项式系数估值和',intervals,'个半圆网格区间。')


def anchor():
    """引理 3.1–3.4 的有限实例。区间左闭右开，保留等号。"""
    lines = [(i,j,c) for i,j in [(1,0),(0,1),(1,1)] for c in (-1,0,1)]
    def sign(x):
        return (x>0)-(x<0)
    total = 0
    for s in range(1,5):
        for arrangement in combinations(lines,s):
            signs = {tuple(sign(i*x+j*y-2*c) for i,j,c in arrangement)
                     for x,y in product(range(-5,6), repeat=2)}
            upper = sum(comb(s,d)*sum(comb(s,j) for j in range(3-d)) for d in range(3))
            assert len(signs) <= upper <= 9*(s+1)**2
            total += 1
    tests = count = 0
    for h in range(2,9):
        for t,z0,z in product(range(h),repeat=3):
            for mu,b in product((1,6), (F(-1,16),F(0),F(1,16))):
                a = F(1,2)
                y = (a + (mu*t+b)*z0/h)%1
                direct = (a + (mu*t+b)*z/h)%1
                lifted = y+F((z-z0)*mu*t,h)+F(z-z0,h)*b
                assert lifted%1 == direct
                tests += 1
    for k,f in product(range(2,6),range(2,5)):
        seen = {}
        for x,y in product(range(12),repeat=2):
            u = [x+j*y for j in range(k)]
            comparisons = tuple(sign(a*f-12*(v+z*f)) for a in u
                                for v in range(f) for z in range(-1,k+1))
            word = tuple(a%12*f//12 for a in u)
            assert seen.setdefault(comparisons,word) == word
            count += 1
        assert len(seen) <= 9*(3*k*k*f+1)**2
    print('第 3 节复算',total,'个直线配置、',tests,'次重新锚定及',count,'组标量词。')


def local_lemma():
    """用共享比特的四个事件检验条件概率，再独立核查分行和尾界。"""
    # Each event prescribes a run of five ones. Adjacent runs share one bit.
    support = [set(range(i, i+5)) for i in (0,4,8,12)]
    z = [F(1,12), F(1,8), F(1,10), F(1,16)]
    def avoid(t):
        # Inclusion-exclusion over the union of the prescribed bit sets.
        return sum(F((-1)**len(u), 2**len(set().union(*(support[i] for i in u))))
                   for j in range(len(t)+1) for u in combinations(t,j))

    cond = 0
    for i,a in enumerate(support):
        rhs = z[i]
        for j,b in enumerate(support):
            if j != i and a & b:
                rhs *= 1-z[j]
        assert F(1,2**len(a)) <= rhs
        for r in range(4):
            for t in combinations(set(range(4))-{i},r):
                p, q = avoid(t), avoid(t+(i,))
                assert q > 0 and (p-q)/p <= z[i]
                cond += 1
    rows = 0
    for counts in product(range(1,6), repeat=5):
        s = [j for j,c in enumerate(counts) for _ in range(c)]
        m = max(counts)
        for j in range(m):
            a = s[j::m]
            assert len(set(a)) == len(a) >= len(s)//m
            rows += 1
    # The exponential bound uses e^(1/8) < 1/(1-1/8).
    for n in range(1,301):
        t = sum(comb(n,i) for i in range(n//4+1))
        assert F(2*t,2**n) <= 2*F(7,8)**n
    assert 100*(F(1,8)-F(1,32)-F(2,500)) > 1
    print('第 4 节复核',cond,'组条件概率、',rows,'行和 300 组二项尾界。')


def returns():
    """重下标间隔与式 (5.2)，两侧命中切点，闭弧上的旋转网格。"""
    triples = steps = cuts = arcs = 0
    for k in range(4,19):
        # 实提升取在同一个长度为 2/k² 的小盒中。
        for h in range(1,5):
            for t in range(h):
                if gcd(t,h) != 1:
                    continue
                v = F(1,k**4)
                X = [(F(1,3)+j*(t+v)/h)%1 for j in range(k)]
                for a in range(h):
                    J = list(range(a,k,h))
                    if len(J) < 2:
                        continue
                    left,right = J[0],J[-1]
                    assert min(y-x for x,y in zip(J,J[1:])) == h
                    assert X[right]-X[left] <= F(2,k*k)
                    for i,j,z in combinations(J,3):
                        assert (z-j)*(X[j]-X[i]) == (j-i)*(X[z]-X[j])
                        triples += 1
                    assert X[left+h]-X[left] == (X[right]-X[left])/(len(J)-1) == v
                    steps += 1
        for w in [F(-1,k**3), F(1,k**3)]:
            for b in range(k):
                # b 为命中切点的下标，含第一个或最后一个下标。
                points = [F(1,2)+(j-b)*w for j in range(k)]
                samples = [(x+F(1,2))%1-F(1,2) for x in points]
                assert samples[b] == F(-1,2)
                assert max(points)-min(points) < F(1,2)
                assert 2*F(k+1,k*k)*abs(w) < abs(w)
                for x,y in combinations(samples,2):
                    assert min(abs(x-y),1-abs(x-y)) >= abs(w)
                cuts += 1
    for h in range(2,38):
        for a in range(1,h):
            s = h//gcd(h,a)
            grid = Counter(F(z*a,h)%1 for z in range(h))
            assert len(grid) == s and set(grid.values()) == {h//s}
            for length in (F(0), F(1,s), F(1,5), F(1,2)):
                assert sum(x <= length for x in grid) <= length*s+1
                arcs += 1
    print('第 5 节核算',triples,'组三点恒等式、',steps,'组返回、',cuts,'次切点命中和',arcs,'个闭弧计数。')


def keys():
    """复算引理 6.1 的分离、图 1 和定理 6.3 中的两类概率。"""
    tested = bands = signatures = conflicts = 0
    for q,d,lam in [(4,3,3), (5,2,6), (9,2,2)]:
        n = q**d
        assert gcd(lam,n) == 1
        pts = [tuple(q*((F(i*lam,q**j)+F(1,2))%1-F(1,2)) for j in range(1,d+1))
               for i in range(n)]
        for i,j in combinations(range(n),2):
            z = (i-j)*lam
            a = max(b for b in range(d) if z%q**b == 0)
            u = z//q**a
            assert u%q != 0
            assert (pts[i][a]-pts[j][a]-u)%q == 0
            assert abs(pts[i][a]-pts[j][a]) >= 1
            assert sum((x-y)**2 for x,y in zip(pts[i],pts[j])) >= 1
            tested += 1
    z = F(3,5)**2
    assert 1-z == F(4,5)**2 and 2-z == F(41,25)
    for offset,a in product(range(21), range(6)):
        band = Counter()
        for j in range(-12,13):
            t = F(j)+F(a,6)
            band[floor(t*t+F(offset,10)),t >= 0] += 1
        assert max(band.values()) <= 2
        assert all(band[m,True]+band[m,False] <= 4 for m,side in band)
        bands += 1
    p = F(1,5)
    for labels in product(range(2),repeat=4):
        q = sorted(set(labels))
        for bits in product(range(2), repeat=4):
            for target in range(2):
                u = {l for l,b in zip(labels,bits) if b != target}
                v = {l for l,b in zip(labels,bits) if b == target}
                prob = F(0)
                for flips in product(range(2),repeat=len(q)):
                    f = dict(zip(q,flips))
                    if all((b+f[l])%2 == target for l,b in zip(labels,bits)):
                        prob += p**sum(flips)*(1-p)**(len(q)-sum(flips))
                if u & v:
                    assert prob == 0
                    conflicts += 1
                else:
                    assert prob == p**len(u)*(1-p)**len(v)
                assert prob <= (1-p)**len(q) and prob <= p**len(u)
                signatures += 1
    assert 2*F(1,100000)-F(1,100*80) == -F(21,200000)
    print('第 6 节核对',tested,'对缩放点、',bands,'组范数带及',signatures,'组翻转要求，其中冲突',conflicts,'组。')


def digits():
    """命题 7.1 的数位与定理 7.2 的半区间。"""
    # 模四取 0011。公差为二时也不出现单色三项。
    n = 4
    c = (0,0,1,1)
    for a,d in product(range(n),range(1,n)):
        assert len({c[(a+j*d)%n] for j in range(3)}) == 2
    triples = midpoints = 0
    for m in (1,2,3,4):
        words = [tuple(c[(x//n**i)%n] for i in range(m)) for x in range(n**m)]
        for a in range(len(words)):
            for d in range(1,(len(words)-1-a)//2+1):
                i = max(i for i in range(m) if d%n**i == 0)
                e = d//n**i
                assert e%n != 0
                assert all((a+j*d)//n**i == a//n**i+j*e for j in range(3))
                assert len({words[a+j*d] for j in range(3)}) > 1
                triples += 1
    for r in [256,625,1296,2401,4096,6561,10000]:
        b = isqrt(isqrt(r))
        s = (r.bit_length()-1)//4
        assert b**4 <= r < (b+1)**4 and 2**(4*s) <= r < 2**(4*s+4)
        assert 2**s*(1+s*b*b) <= r
        colors = {}
        for i in range(b**s):
            x = tuple((i//b**j)%b for j in range(s))
            key = tuple(t >= (b+1)//2 for t in x)+(sum(t*t for t in x),)
            colors.setdefault(key,[]).append(i)
        assert len(colors) <= r
        for row in colors.values():
            for i,j in combinations(row,2):
                assert (i+j)%2 or (i+j)//2 not in row
                midpoints += 1
        for x,y,z in product(range(b),repeat=3):
            if len({w >= (b+1)//2 for w in (x,y,z)}) == 1:
                assert abs(x-2*y+z) <= b-2+b%2 < b
    print('第 7 节核对',triples,'组三项数位乘积及',midpoints,'对同色端点的中点条件。')


def focus():
    """附录的初始值及聚焦递推中块下标的算术。"""
    a = 1
    for t in range(2):
        a = 2*a*(2**a+1)
    assert a == 780
    checks = 0
    for k,m in product(range(3,7),range(1,9)):
        for B in range(k-1,12):
            for delta in range(1,B):
                for b in range(1,B-(k-2)*delta+1):
                    q = b+(k-1)*delta
                    assert q <= B+delta <= 2*B-1
                    for f in range(1,m+1):
                        new = (q-1)*m+f
                        assert 1 <= new <= 2*m*B
                        # d=0 对应新增的那条臂，其公差为 mΔ。
                        for d in range((f-1)//(k-1)+1):
                            for s in range(1,k):
                                block = b+(k-1-s)*delta
                                assert 1 <= block <= B and 1 <= f-s*d <= m
                                assert new-s*(m*delta+d) == (block-1)*m+f-s*d
                                checks += 1
    print('附录 A 得 F(2,3)=780，复核',checks,'次臂上位置的分块恒等式。')


if __name__ == "__main__":
    short_progressions()
    mesh()
    anchor()
    local_lemma()
    returns()
    keys()
    digits()
    focus()


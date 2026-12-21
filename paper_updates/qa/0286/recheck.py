"""第 286 篇的有限检查。引用类型来自原始环境，数值例子独立于 PDF 检查。"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re
import fitz


def references():
    root = Path(__file__).resolve().parents[2]
    en = root/'original/0286'
    src = (en/'build/source/main.tex').read_text('utf-8')
    tr = (root/'translated/0286/main.tex').read_text('utf-8')
    # 只看文中四个对象的交叉引用。原 PDF 对这些引用都用了 Theorem。
    tags = {'lem:smoothing': ('lemma', '引理', 2),
            'lem:energy': ('lemma', '引理', 3),
            'lem:bounded-modes': ('lemma', '引理', 4),
            'prop:rigidity': ('proposition', '命题', 5)}
    refs = [(463, 6, 4), (487, 7, 4), (506, 7, 4), (600, 8, 2),
            (611, 8, 3), (655, 9, 4), (684, 9, 5)]
    for label, (kind, name, n) in tags.items():
        env = r"\\begin\{"+kind+r"\}\s*\\label\{"+label+r"\}"
        assert all(len(re.findall(env, t)) == 1 for t in [src, tr])
        fmt = r"\Crefname{"+kind+"}{"+name+"}{"+name+"}"
        assert tr.count(fmt) == 1
    def seq(t):
        return [(i, tags[z][2]) for i, line in enumerate(t.splitlines(), 1)
                for z in re.findall(r"\\Cref\{([^}]*)\}", line) if z in tags]
    assert seq(src) == [(line, n) for line, _, n in refs]
    assert [n for _, n in seq(tr)] == [n for _, _, n in refs]
    def compact(file):
        with fitz.open(file) as d:
            return [re.sub(r'\s+', '', p.get_text()) for p in d]
    english = compact(next(en.glob('*.pdf')))
    chinese = ''.join(compact(root/'output/286_zh.pdf'))
    for (page, n), times in Counter((p, n) for _, p, n in refs).items():
        assert english[page-1].count('Theorem'+str(n)) == times
    # 排除编号 3.3 等外部引文，逐项比对标签所在正文与七处引用。
    for _, name, n in tags.values():
        times = sum(1 for _, _, j in refs if n == j)
        assert len(re.findall(name+str(n)+r'(?!\.?\d)', chinese)) == times+1
    return len(refs)


def sq(z):
    return z.real*z.real+z.imag*z.imag


def parity():
    # 单个空间频率与有限个角向频率。只做小的整数和二进有理数运算。
    telescopes = projections = 0
    for p, q in product(range(-3, 4), repeat=2):
        a, b = (q+1j*p)/2, (-q+1j*p)/2
        w = {j: complex((2*j+p)%5-2, (j*j+q)%7-3) for j in range(-6, 7)}

        def x(u, j):
            return a*u.get(j-1, 0)+b*u.get(j+1, 0)

        def term(j):
            h = a*w.get(j, 0)-b*w.get(j+2, 0)
            return (x(w, j+1)*h.conjugate()).real

        for m in range(-7, 8):
            assert sum(term(j) for j in range(m, 7, 2)) == sq(a*w.get(m, 0))
            assert (4*sq(a*w.get(m, 0)))**2 <= (
                16 * sum(sq(x(w, j)) for j in range(-7, 8))
                * sum((p*p+q*q)*sq(z) for z in w.values()))
            telescopes += 1
            for n in range(6):
                end = m+2*n
                segment = {j: w.get(j, 0) for j in range(m, end+1, 2)}
                # 保留区间内的输运残差，不将试验多项式假定为不变函数。
                for k in range(m-2, end+3):
                    expected = 0
                    if k == m-1:
                        expected = b*w.get(m, 0)
                    elif k == end+1:
                        expected = a*w.get(end, 0)
                    elif m < k < end and (k-m) % 2:
                        expected = x(w, k)
                    assert x(segment, k) == expected
                    projections += 1
    return telescopes, projections


def signs():
    # 复内积对第一变元线性。式 (20) 后取满足递推式的两项。
    for u, v in product(range(-7, 8), repeat=2):
        b = complex(u, v)
        y = 1j*(-b)-1j*b
        assert b*y.conjugate() == 2j*sq(b)
    # 取有理单位半圆上的样本，核对两种边界权重和法向反转。
    for j in range(-20, 21):
        t = F(j, 21)
        eta, w = 2*t/(1+t*t), (1-t*t)/(1+t*t)
        assert -1 < eta < 1 and w > 0 and 1-eta**2 == w*w
        assert w*(1/w) == 1
        assert (-w)*(-w) == w*w
    return 225, 41


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print("references", references())
    print("parity sums and projected coefficients", parity())
    print("inner products and weights", signs())

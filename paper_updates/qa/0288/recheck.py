"""0288 的局部复核。有限样本和 PDF 引用校验不构成独立的数学证明。"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import re

import fitz


def dyadic():
    # 有限周期的平稳例子，给起始相位赋均匀分布。
    # 直接核对二阶矩差、最大弦偏差及 (2.1)。用向下舍入求根给出右端的有理下界。
    from math import isqrt
    scale = 10**20
    checks = 0
    for period in range(1, 7):
        for word in product((-1, 2), repeat=period):
            def sums(start, length):
                return sum(word[(start+t) % period] for t in range(length))

            e0 = F(sum(y*y for y in word), period)
            old, vs = e0, []
            for h in range(1, 7):
                n = 2**h
                a = [F(sums(r, n), n) for r in range(period)]
                e = sum(x*x for x in a)/period
                v = sum((F(sums(r, n//2), n//2)-x)**2 for r, x in enumerate(a))/period
                assert old - e == v >= 0
                vs.append(v)
                assert sum(vs) == e0 - e
                old = e
                zsq = sum(max(abs(sums(r, t)-t*x) for t in range(n+1))**2
                          for r, x in enumerate(a)) / (period*n*n)
                terms = [v/(4*2**a) for a, v in enumerate(reversed(vs)) if v]
                if len(terms) <= 1:
                    assert zsq <= sum(terms)
                else:
                    lower = sum(F(isqrt(v.numerator*scale**2//v.denominator), scale)
                                for v in terms)
                    assert zsq <= lower**2
                checks += 1
    return checks


def shear():
    # 式 (3.7) 同时检查从两端求解时的符号与幂次。
    count = 0
    for n, a, b in product(range(1, 10), (2, 3, 5), (2, 3, 5)):
        if a == b:
            continue
        q = F(a, b)
        for offset in range(-2, 3):
            h = {t: (-1)**(t % 2)*(t+offset) for t in range(-n, n)}
            f = {t: F(x, b) for t, x in h.items()}
            def solved(t):
                if q < 1:
                    return sum(q**(t-1-s)*f[s] for s in range(-n, t))
                return -sum(q**(t-1-s)*f[s] for s in range(t, n))
            u = {t: solved(t) for t in range(-n, n+1)}
            assert u[-n if q < 1 else n] == 0
            assert max(map(abs, u.values())) <= 2*n*max(map(abs, f.values()))
            for t in h:
                assert h[t]+a*u[t]-b*u[t+1] == 0
                count += 1
    return count


def windows():
    # 用所有余类计数。组与滞后量在这里独立取小值，不用于近似庞大的递推词族。
    count = 0
    for h, d in product((4, 8, 16, 32, 64, 128), (2, 4, 8, 16, 32, 64)):
        if 2*d-1 > h:
            continue
        skipped = 0
        for r in range(h):
            past = list(range(r, r+d-1))
            future = list(range(r+d, r+2*d-1))
            assert all(y-x == d for x, y in zip(past, future))
            skipped += len({x//h for x in past+future}) > 1
            count += 1
        assert skipped == 2*d-2
        assert 1-F(2*d, 100*(d-1)) >= F(96, 100)
    return count


def characters():
    # 在包含零向量的全空间上枚举特征标，保留对角项。
    count = 0
    for s in (1, 2, 3):
        vectors = list(product((0, 1), repeat=2*s))
        def chi(u, v):
            return (-1)**sum(u[i]*v[s+i]+v[i]*u[s+i] for i in range(s))
        rows = {u: [chi(u, v) for v in vectors] for u in vectors}
        for u, w in product(vectors, repeat=2):
            assert chi(u, u) == 1
            assert sum(x*y for x, y in zip(rows[u], rows[w])) == len(vectors)*(u == w)
            count += 1
    assert 2*F(55, 1000)+(1+F(2, 100))/2 == F(62, 100)
    assert (F(96, 100)-F(1, 100))*F(96, 100) == F(912, 1000)
    return count


def references():
    # 原版 PDF 把共用定理计数器的引理、命题也引用为 Theorem。
    # 以声明环境和标签为准逐项定位，跨行时多个链接矩形对应同一条引用。
    here = Path(__file__).resolve().parent
    root = here.parents[1]
    orig, zh = root / 'original/0288', root / 'translated/0288'
    rows = json.loads((here / 'crossrefs.json').read_text(encoding="utf-8"))
    assert len(rows) == 19 and sum(len(row['src']) for row in rows) == 48
    en_files = {p.name: p.read_text(encoding="utf-8") for p in (orig/'build/sections').glob('*.tex')}
    cn_all = '\n'.join(p.read_text(encoding="utf-8") for p in (zh/'sections').glob('*.tex'))
    with fitz.open(orig/'paper.pdf') as en, fitz.open(root/'output/288_zh.pdf') as cn:
        orig_text = [''.join(p.get_text().split()).replace('-', '') for p in en]
        src_links = [(p.number+1, l) for p in en for l in p.get_links()]
        trg_links = [(p.number+1, l) for p in cn for l in p.get_links()]
        chinese = [''.join(p.get_text().split()) for p in cn]
        for row in rows:
            title, key = row['printed'], row['key']
            num = title[2:]
            tag = r'\Cref{' + key + '}'
            kind = 'lemma' if key.startswith('lem:') else 'proposition'
            assert title[:2] == ('引理' if kind == 'lemma' else '命题')
            declaration = re.compile(r'\\begin\{'+kind+r'\}(?:\[[^]]*\])?\s*\\label\{'+re.escape(key)+r'\}')
            assert len(declaration.findall('\n'.join(en_files.values()))) == 1
            assert len(declaration.findall(cn_all)) == 1
            loc = [[p, i] for p in sorted(en_files)
                   for i, line in enumerate(en_files[p].splitlines(), 1) for _ in range(line.count(tag))]
            assert loc == row['src'] and cn_all.count(tag) == len(loc)
            pattern = r'Theorem' + re.escape(num) + r'(?!\d)'
            assert sum(len(re.findall(pattern, t)) for t in orig_text) == len(loc)
            assert [i for i, l in src_links if l.get('nameddest') == 'theorem.'+num] == row['english_link_pages']
            dest = row['destination']
            assert dest.startswith(kind+'*.')
            links = [(i, l) for i, l in trg_links if l.get('nameddest') == dest]
            assert [i for i, l in links] == row['linked_from']
            assert all(l['page']+1 == row['target'] for i, l in links)
            assert title in chinese[row['target']-1]
            # 不统计对参考文献的同号引用，仅读命中目标的矩形。
            caption = ''.join(''.join(cn[i-1].get_textbox(l['from']).split()) for i, l in links)
            assert caption.count(title) == len(loc), (key, caption)
        assert len(cn) == 35 and len(cn.get_toc()) == 28
        assert cn.get_toc()[-1][1:] == ['参考文献', 34]
        assert '参考文献[1]S.-N.Chow' in chinese[33]
        assert [i for i, t in enumerate(chinese, 1) if re.search('图[123][：:]',t)] == [15, 16, 30]
        assert re.search('表1[：:]',chinese[29])
    return len(rows), sum(len(row['src']) for row in rows)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    print("PDF kinds, references", references())
    print("stationary blocks, shear steps", dyadic(), shear())
    print("window residues, pairs of characters", windows(), characters())


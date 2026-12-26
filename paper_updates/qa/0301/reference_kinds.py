"""第 301 篇英文 PDF 的称谓复现实验。所有编译和辅助文件改动仅发生在临时目录。"""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import shutil
import subprocess
import sys

import fitz


def glyphs(page):
    return [(span['font'].split('+')[-1], c[1], *c[2])
            for span in page.get_texttrace() for c in span['chars'] if c[1] >= 0]


def urls(document):
    return {a['uri'] for p in document for a in p.get_links() if a['kind'] == fitz.LINK_URI}


def run(work, *cmd):
    proc = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout.decode(errors='replace')[-2400:], file=sys.stderr)
        proc.check_returncode()


def inspect(source):
    with TemporaryDirectory() as directory, fitz.open(source/'paper.pdf') as original:
        work = Path(directory)/'english'
        shutil.copytree(source/'build', work)
        tex = ['pdflatex', '-no-shell-escape', '-halt-on-error', '-interaction=nonstopmode', 'paper.tex']
        run(work, *tex)
        run(work, 'bibtex', 'paper')
        for _ in range(3):
            run(work, *tex)
        with fitz.open(work/'paper.pdf') as rebuilt:
            assert len(rebuilt) == len(original) == 25
            changed_pages = [p.number+1 for p,b in zip(original,rebuilt) if glyphs(p) != glyphs(b)]
        aux = work/'paper.aux'
        s = aux.read_text(encoding='utf-8')
        pat = re.compile(r'(\\newlabel\{([^}]+)@cref\}\{\{\[)(lemma|proposition|corollary|definition)\]')
        refs = {}
        for x in sorted((work/'sections').glob('*.tex')):
            t = x.read_text(encoding='utf-8')
            for m in re.finditer(r'\\Cref\{([^}]+)\}',t):
                for name in m[1].split(','):
                    refs.setdefault(name, []).append([x.name, t.count('\n',0,m.start())+1])
        numbers = dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}',s))
        records = [dict(label=m[2], environment=m[3], number=numbers[m[2]], uses=refs.get(m[2], []))
                   for m in pat.finditer(s)]
        assert Counter(r['environment'] for r in records) == {
            'lemma': 15, 'proposition': 2, 'corollary': 1, 'definition': 1}
        # 仅覆写下一次编译读取的临时 .aux 中的类型前缀。正文、编号及标签均不变。
        aux.write_bytes(pat.sub(r'\1theorem]',s).encode())
        run(work, *tex)
        with fitz.open(work/'paper.pdf') as alternate:
            assert len(alternate) == len(original)
            assert alternate.get_toc() == original.get_toc()
            assert urls(alternate) == urls(original)
            count = 0
            for p,b in zip(original,alternate):
                g = glyphs(p)
                assert g == glyphs(b), f'第 {p.number+1} 页的字形序列或位置不同'
                count += len(g)
            return dict(pages=len(original), original_bookmarks=len(original.get_toc()),
                        external_addresses=len(urls(original)), pymupdf=fitz.VersionBind,
                        tex=(work/'paper.log').read_text(encoding='utf-8',errors='replace').splitlines()[0].split(' (preloaded')[0],
                        different_pages_before_aux_experiment=changed_pages,
                        exact_glyphs_after_aux_experiment=count, aliases=records)


if __name__ == '__main__':
    base = Path(__file__).resolve().parents[2]/'original'/'0301'
    print(json.dumps(inspect(Path(sys.argv[1]) if len(sys.argv)>1 else base),
                     ensure_ascii=False,indent=2))

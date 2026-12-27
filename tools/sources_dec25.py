"""核对 2026 年 12 月 25 日版八篇新稿及第 753 篇修订稿的正文位置。"""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote

from source_plan import ROOT, PIN as PREVIOUS, check, read_sources
from upstream import compare, parse_contents, title_key

PIN = '0364b3e06d1c3b91010358658966a9ae79491f15'
REPORT = ROOT / 'upstream-2026-12-27.json'
MAP = ROOT / 'plan-757-764.json'
GUIDE = MAP.with_suffix('.md')
URL = 'https://github.com/openai/math/blob/'


def catalogue(size):
    with (ROOT / f'catalogue-{size}.csv').open(encoding='utf-8-sig', newline='') as f:
        rows = list(csv.reader(f))[1:]
    check([r[0] for r in rows] == [str(i + 1) for i in range(size)] + ['VP'], '目录编号')
    return rows


def diff_upstream(repo, review, previous, papers):
    """用两个锁定提交的实际目录重算路径、题名、PDF 对象及其他文件的差异。"""
    def git(*args):
        return subprocess.check_output(['git', '--no-replace-objects', '-C', str(repo), *args])

    def snap(commit):
        contents = git('show', commit + ':CONTENTS.md')
        tree = git('ls-tree', '-rz', commit, '--', 'preprints').split(b'\0')
        files = {r.split(b'\t', 1)[1].decode(): r.split()[2].decode() for r in tree if r}
        return parse_contents(contents.decode('utf-8-sig')), files

    index = {unquote(r[5].split('/' + PREVIOUS + '/')[1]): {'id': r[0], 'title': r[2]}
             for r in catalogue(756)}
    before, after = snap(PREVIOUS), snap(PIN)
    diff = compare(index, before, after)
    check(diff['listed'] == 764 and len(diff['review']) == 9, '目录变动')
    check([k for k in after[0] if k not in before[0]] == [p['pdf_path'] for p in papers[1:]],
          '新增稿件顺序')
    check(all(after[0][p['pdf_path']]['title'] == p['title_en'] for p in papers), '上游题名')
    flags = {v['path']: v['changes'] for v in diff['review']}
    check(flags.pop(previous['pdf_path']) == ['revised_pdf', 'source_or_companion_changed'],
          '修订稿类型')
    check(all(t == ['new'] for t in flags.values()), '疑似重列')
    changed = {p for p in before[1].keys() | after[1].keys() if before[1].get(p) != after[1].get(p)}
    check(changed == {f['path'] for p in papers for f in p['files']}, '未登记的原稿变动')
    check(all(p['main_blob'] not in set(before[1].values()) for p in papers[1:]), '主文件重列')
    vp = review['legacy_vp']
    check(before[1][vp['path']] == vp['old_blob'] == after[1][vp['path']] == vp['blob'], 'VP')
    for name, record in review['overview'].items():
        for commit, key in [(PREVIOUS, 'previous'), (PIN, 'current')]:
            check(git('rev-parse', commit + ':' + name).decode().strip() == record[key], name)
    old = read_sources(repo, previous, PREVIOUS)[previous['next_source']]
    new = read_sources(repo, papers[0], PIN)[papers[0]['next_source']]
    check(len(old) == len(new) == 51043, '修订稿行数')
    delta = [i for i, (a, b) in enumerate(zip(old, new), 1) if a != b]
    check(delta == list(range(40447, 40455)), '修订稿差异范围')
    check(b'Proposition 18.3 (p. 479)' in git('show', PIN + ':' +
          previous['pdf_path'].rsplit('/', 1)[0] + '/README.md'), '上游更正位置')


def scan(repo, paper):
    tex = read_sources(repo, paper, PIN)
    lines = tex.pop(paper['next_source'])
    check(not tex, '有尚未识别的附稿或插图源码')

    def hits(pattern, start=0):
        rx = re.compile(pattern)
        return [i for i, s in enumerate(lines, 1) if i > start and rx.search(s.split('%', 1)[0])]

    def one(pattern):
        item, = hits(pattern)
        return item

    start = one(r'^\s*\\begin\{document\}')
    end = one(r'^\s*\\end\{document\}')
    check(not any(s.strip() for s in lines[end:]), '正文后有其他内容')
    check(not hits(r'^\s*\\(?:input|include)\b', start), '未处理的外部输入')
    check(lines[one(r'^\s*\\author\b')-1].strip() == r'\author{OpenAI}', '作者')
    figures = [list(x) for x in zip(hits(r'^\s*\\begin\{figure\*?\}', start),
                                     hits(r'^\s*\\end\{figure\*?\}', start), strict=True)]
    return dict(index=paper['index'], main_blob=paper['main_blob'], lines=len(lines),
                document=[start, end], title=one(r'^\s*\\title\b'),
                author=one(r'^\s*\\author\b'), date=one(r'^\s*\\date\b'),
                abstract=[one(r'^\s*\\begin\{abstract\}'), one(r'^\s*\\end\{abstract\}')],
                contents=hits(r'\\tableofcontents\b', start),
                parts=hits(r'^\s*\\part\b', start),
                sections=hits(r'^\s*\\section\b', start),
                subsections=hits(r'^\s*\\subsection\b', start),
                subsubsections=hits(r'^\s*\\subsubsection\b', start),
                index_heads=hits(r'^\s*\\ixhead\b', start), figures=figures,
                bibliography=[one(r'^\s*\\begin\{thebibliography\}'),
                              one(r'^\s*\\end\{thebibliography\}')],
                bibitems=hits(r'^\s*\\bibitem\b', start))


def validate(review, previous, papers, maps):
    check((review['previous'], review['current']) == (PREVIOUS, PIN), '底本')
    check((review['previous_total'], review['current_total']) == (756, 764), '总数')
    check((review['added_files'], review['modified_files']) == (24, 3), '文件数')
    check(review['previous_review'] == 'upstream-2026-12-20.json', '旧版链接')
    update, = review['revised_manuscripts']
    check(update['index'] == previous['index'] == 753 and update['previous_commit'] == PREVIOUS
          and update['previous_record'] == review['previous_review'], '旧版篇号')
    for key in ['pdf_blob', 'main_blob']:
        check(previous[key] == update['previous_' + key] != update['current'][key], key)
    check(update['pdf_page'] == 479 and update['corrected_source_lines'] == [40447, 40454],
          '更正位置')
    rows = catalogue(764)
    check(rows[-1][5].endswith('/' + review['legacy_vp']['path']), 'VP 路径')
    for records in (papers, maps):
        check([p['index'] for p in records] == [753, *range(757, 765)], '新旧稿件次序')
    check(len({title_key(r[2]) for r in rows[756:-1]}) == 8 and
          not {title_key(r[2]) for r in rows[756:-1]} & {title_key(r[2]) for r in rows[:756]},
          '同名稿件')
    for key in ('pdf_blob', 'main_blob', 'source_tree'):
        check(len({p[key] for p in [previous, *papers]}) == 10, key)
    for p, m in zip(papers, maps, strict=True):
        i = p['index']
        row = rows[i - 1]
        check(p['family_id'] == (386 if i == 753 else 387), '成果编号')
        check(row[2] == p['title_en'] and row[5] == URL + PIN + '/' + p['pdf_path'], '目录链接')
        check(m['main_blob'] == p['main_blob'] and p['next_line'] == 1, '正文起点')
        check(len(p['files']) == p['source_files'] == 3, '文件清单')
        blobs = {f['path']: f['sha'] for f in p['files']}
        check(len(blobs) == 3 and blobs[p['pdf_path']] == p['pdf_blob'] and
              blobs[p['next_source']] == p['main_blob'] and p['pdf_pages'] > 0, '原稿对象')
        for f in p['files']:
            check(f['size'] > 0 and re.fullmatch('[0-9a-f]{40}', f['sha']) and
                  re.fullmatch('[0-9a-f]{64}', f['sha256']), '对象摘要')
        a, b = m['abstract']
        c, d = m['bibliography']
        start, end = m['document']
        check(1 <= m['title'] < m['author'] < m['date'] < start < a < b < c < d < end <= m['lines'],
              '文档范围')
        check(len(m['contents']) == 1 and m['sections'] and m['bibitems'], '目录、正文或文献')
        starts = set()
        for key in ('parts', 'sections', 'subsections', 'subsubsections', 'contents', 'index_heads'):
            points = m[key]
            check(points == sorted(set(points)) and not starts.intersection(points)
                  and all(b < n < c for n in points), key)
            starts.update(points)
        check(m['bibitems'] == sorted(set(m['bibitems'])) and
              all(c < n < d for n in m['bibitems']), '参考文献')
        end_fig = b
        for x, y in m['figures']:
            check(end_fig < x < y < c, '图的范围')
            end_fig = y


def render(papers, maps):
    base = URL + PIN + '/'
    out = ['# 12 月 25 日新增论文与第 753 篇修订稿', '',
           f'按[上游目录第 387 组]({base}CONTENTS.md#family-387)的原顺序追加第 757–764 篇。'
           '工作题名用于定位。八篇登记时均待全文翻译，起点为各自 §build/main.tex§ 第 1 行。'
           '第 753 篇的两版共用原编号，均需处理。'
           '最新翻译进度见[逐篇清单](catalogue-764.csv)，另列的 VP 旧稿不占编号。', '',
           '| 编号 | 工作题名及原文 | 页数 | 主文件行数 | 摘要 | 分部 | 节 | 图 | 文献条数 |',
           '|---:|---|---:|---:|---|---:|---:|---:|---:|']
    for p, m in zip(papers, maps, strict=True):
        source = base + p['next_source']
        x, y = m['abstract']
        out.append(f"| {p['index']} | [{p['title_zh']}]({base}{p['pdf_path']}) | {p['pdf_pages']} "
                   f"| [{m['lines']}]({source}#L1) | [{x}–{y}]({source}#L{x}-L{y}) | "
                   f"{len(m['parts'])} | {len(m['sections'])} | {len(m['figures'])} | "
                   f"[{len(m['bibitems'])}]({source}#L{m['bibliography'][0]}) |")
    source = papers[0]['next_source']
    out += ['', '## 第 753 篇的两个版本', '',
            f'[修订说明]({base}{papers[0]["pdf_path"].rsplit("/", 1)[0]}/README.md)指出，'
            '第 479 页命题 18.3 证明中，原先对两个列表一起给出的界只适用于其中一个列表。'
            '修订稿分别说明两个列表的估计，并澄清了新增运算的输入个数所用的尺度。'
            '上游说明定理陈述未变。两版均为 606 页。'
            f'正文差异集中在第 40447–40454 行，参见[旧版]({URL}{PREVIOUS}/{source}#L40447-L40454)'
            f'及[修订版]({base}{source}#L40447-L40454)。翻译时以修订版为正文底本，另译旧版差异，保留两版出处。',
            '', '## 续译与复核', '',
            '[定位数据](plan-757-764.json)按原稿行号记录题名、作者、日期命令、摘要、目录、分部、三级节标题、'
            '索引分组、插图环境和各条文献。节数按 §section§ 命令计，含不编号的节。'
            '标题前的内容、各段之间的证明和脚注、文献后的内容均保留。'
            '第 762 篇的目录命令位于行内，仍按实际行号登记。'
            '第 760 篇源文件末尾的空行计入行数。', '',
            '[增量记录](upstream-2026-12-27.json)列出各文件的 Git 对象、字节数和 SHA-256。'
            '运行 §python tools/sources_dec25.py§ 检查编号、对象关联、定位范围及本文档。'
            '使用 §python tools/sources_dec25.py --upstream ../en§ 从持有两个提交的英文仓库重建对照结果。'
            '定位核验不计作翻译完成、数值复算或独立证明。', '']
    return '\n'.join(out).replace('§', chr(96))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    report = json.loads(REPORT.read_bytes())
    previous = json.loads((ROOT / 'upstream-2026-12-20.json').read_bytes())['added_manuscripts'][0]
    papers = [report['revised_manuscripts'][0]['current']] + report['added_manuscripts']
    if args.upstream:
        diff_upstream(args.upstream, report, previous, papers)
        maps = [scan(args.upstream, p) for p in papers]
    else:
        check(not args.write, '写入时必须指定 --upstream')
        maps = json.loads(MAP.read_bytes())
    validate(report, previous, papers, maps)
    guide = render(papers, maps)
    if args.write:
        MAP.write_bytes((json.dumps(maps, indent=2, ensure_ascii=False) + '\n').encode())
        GUIDE.write_bytes(guide.encode())
    check(json.loads(MAP.read_bytes()) == maps and GUIDE.read_text(encoding='utf-8') == guide,
          '定位数据或文档需复核')
    print('已核对第 753 篇换版及第 757–764 篇的目录和定位数据。'
          + ('已逐项复核上游对象。' if args.upstream else '本次为离线核对。'))


if __name__ == '__main__':
    main()

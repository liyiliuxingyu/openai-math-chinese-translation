"""Build and verify source-line maps for the December 19 preprints (753–756)."""
import argparse
import csv
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1] / 'paper_updates'
REVIEW = ROOT / 'upstream-2026-12-20.json'
MAP = ROOT / 'plan-753-756.json'
GUIDE = MAP.with_suffix('.md')
PIN = '25d68c071b4859f800ddbe07a3d51f37830104d2'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read_sources(repo, paper, pin=PIN):
    """Read actual objects, without checking out or executing the upstream TeX."""
    import fitz
    git = ['git', '--no-replace-objects', '-C', str(repo)]
    folder = paper['pdf_path'].rsplit('/', 1)[0]
    tree = subprocess.check_output(git + ['rev-parse', pin + ':' + folder]).decode().strip()
    check(tree == paper['source_tree'], folder)
    entries = subprocess.check_output(git + ['ls-tree', '-r', tree]).decode().splitlines()
    files = {folder + '/' + line.split('\t')[1]: line.split()[2] for line in entries}
    check(files == {f['path']: f['sha'] for f in paper['files']}, folder)
    texts = {}
    for f in paper['files']:
        name = f['path']
        blob = subprocess.check_output(git + ['cat-file', 'blob', files[name]])
        header = b'blob %d\0' % len(blob)
        check(len(blob) == f['size'] and hashlib.sha1(header + blob).hexdigest() == f['sha']
              and hashlib.sha256(blob).hexdigest() == f['sha256'], name)
        if name.endswith('.tex'):
            texts[name] = blob.decode('utf-8').splitlines()
        if name == paper['pdf_path']:
            with fitz.open(stream=blob, filetype='pdf') as pdf:
                check(len(pdf) == paper['pdf_pages'], name)
    return texts


def scan(repo, paper):
    texts = read_sources(repo, paper)
    name = paper['next_source']
    lines = texts.pop(name)
    def hits(pattern):
        return [i for i, line in enumerate(lines, 1) if re.match(r'\s*\\' + pattern, line)]
    def single(pattern):
        i, = hits(pattern)
        return i
    start = single(r'begin\{document\}')
    def body(pattern):
        return [i for i in hits(pattern) if i > start]
    check(single(r'end\{document\}') == len(lines), name)
    figures = []
    for i in body(r'input\b'):
        arg = re.fullmatch(r'\s*\\input\{(figures/[\w-]+)\}\s*', lines[i-1])[1] + '.tex'
        path = str(PurePosixPath(name).parent / arg)
        figures.append([i, arg, len(texts.pop(path))])
    check(not texts, f'Unmapped source files: {list(texts)}')
    return dict(index=paper['index'], main_blob=paper['main_blob'], lines=len(lines),
                title=single(r'title\b'), author=single(r'author\b'), date=single(r'date\b'),
                abstract=[single(r'begin\{abstract\}'), single(r'end\{abstract\}')],
                parts=body(r'(?:part\b|journalpart\b|begin\{rankpart\})'),
                chapters=body(r'(?:mainchapter\{(?!R\})|chapterheading\*\{1\.)'),
                contents=body(r'(?:tableofcontents\b|chapterheading\*\{Contents\})'),
                sections=body(r'(?:section|readersec)\b'),
                references=body(r'mainchapter\{R\}'),
                bibliography=[single(r'begin\{thebibliography\}'), single(r'end\{thebibliography\}')],
                entries=len(body(r'(?:bibitem|refitem)\b')), figures=figures)


def validate(papers, maps):
    with (ROOT / 'catalogue-756.csv').open(encoding='utf-8-sig', newline='') as f:
        rows = list(csv.reader(f))
    for records in (papers, maps):
        check([p['index'] for p in records] == list(range(753, 757)), 'sequence')
    for key in ('pdf_path', 'pdf_blob', 'main_blob', 'title_en'):
        check(len({p[key] for p in papers}) == len(papers), key)
    for p, m in zip(papers, maps):
        idx = p['index']
        row = rows[idx]
        check(row[0] == str(idx) and row[2] == p['title_en']
              and row[5].endswith('/' + p['pdf_path']), str(idx))
        check(p['next_line'] == 1 and m['main_blob'] == p['main_blob'], 'entry point')
        a, b = m['abstract']
        c, d = m['bibliography']
        check(1 <= m['title'] < m['author'] < m['date'] < a < b < c < d < m['lines']
              and m['entries'] > 0, 'front and back matter')
        markers = []
        for key in ('parts', 'chapters', 'contents', 'sections', 'references'):
            starts = m[key]
            check(starts == sorted(starts) and all(b < i < c for i in starts), key)
            markers.extend(starts)
        check(len(set(markers)) == len(markers) and len(m['contents']) == 1
              and m['sections'] and m['parts'], 'body')
        folder = PurePosixPath(p['next_source']).parent
        figures = {f['path'] for f in p['files'] if '/figures/' in f['path']}
        for i, name, length in m['figures']:
            check(b < i < c and length > 0, name)
            figures.remove(str(folder / name))
        check(not figures, 'missing figures')


def render(papers, maps):
    url = 'https://github.com/openai/math/blob/' + PIN + '/'
    out = ['# 第 753–756 篇全文翻译定位表', '',
           f'[2026 年 12 月 19 日原稿]({url}CONTENTS.md)登记时四篇均待译，从各篇 §build/main.tex§ 第 1 行开始。'
           '下表中的行号均指英文原稿。登记时的底本见[756 篇视图](catalogue-756.csv)，第 753 篇更正见[后续增量](plan-757-764.md)，'
           '文件路径、Git 对象和 SHA-256 见[增量记录](upstream-2026-12-20.json)。', '',
           '| 编号 | 工作题名与英文 PDF | 页数 | 主文件行数 | 摘要 | 参考文献环境 | 条数 |',
           '|---:|---|---:|---:|---|---|---:|']
    for p, m in zip(papers, maps):
        source = url + p['next_source']
        def link(pair):
            i, j = pair
            return f'[{i}–{j}]({source}#L{i}-L{j})'
        out.append(f"| {p['index']} | [{p['title_zh']}]({url}{p['pdf_path']}) | {p['pdf_pages']} "
                   f"| [{m['lines']}]({source}#L1) | {link(m['abstract'])} | {link(m['bibliography'])} | {m['entries']} |")
    out += ['', '## 分段与续译', '',
            '[机器可读行号表](plan-753-756.json)列出题名、作者、日期、摘要、目录、分部、章、节和文献环境的位置。'
            '以第 1 行、各级标题和文献环境起点为界依次分段，每段止于下一个起点前一行，末段至文档结束。'
            '图源在主文件调用处一并处理。上游网页如省略大文件内容，可在本地按固定提交与行号定位。', '',
            '第 754、755 篇的节起点包含 §readersec§。第 754 篇以 §rankpart§ 分部，'
            '第 755 篇以 §journalpart§ 分部，第一章另用 §chapterheading§，文献采用 §refitem§。'
            '文献章标题行单列，不计入正文章数。', '']
    for p, m in zip(papers, maps):
        source = url + p['next_source']
        def marks(key):
            return '、'.join(f'[{i}]({source}#L{i})' for i in m[key])
        out.append(f"- 第 {p['index']} 篇有 {len(m['chapters'])} 章、{len(m['sections'])} 个节起点，分部始于第 {marks('parts')} 行。"
                   if m['chapters'] else f"- 第 {p['index']} 篇有 {len(m['sections'])} 个节起点，分部始于第 {marks('parts')} 行。")
        for i, name, length in m['figures']:
            out.append(f"  - [第 {i} 行]({source}#L{i})调入 [{name}]({source.rsplit('/', 1)[0]}/{name})，共 {length} 行。")
    out += ['', '## 复核', '',
            '在翻译仓库根目录运行 §python tools/source_plan.py§，离线检查目录、行号次序、插图覆盖与本表。'
            '若有含该提交的英文仓库及 PyMuPDF，可运行 §python tools/source_plan.py --upstream ../en§，'
            '重新核对原稿目录树、文件对象、字节数、SHA-256、PDF 页数及逐行定位结果。'
            '这些检查只核对原稿及定位信息。', '']
    return '\n'.join(out).replace('§', chr(96))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    review = json.loads(REVIEW.read_bytes())
    check(review['current'] == PIN, 'wrong commit')
    papers = review['added_manuscripts']
    if args.upstream:
        maps = [scan(args.upstream, p) for p in papers]
    else:
        check(not args.write, '--write needs --upstream')
        maps = json.loads(MAP.read_bytes())
    validate(papers, maps)
    if args.write:
        MAP.write_bytes((json.dumps(maps, ensure_ascii=False, indent=2) + '\n').encode())
        GUIDE.write_bytes(render(papers, maps).encode())
    check(maps == json.loads(MAP.read_bytes()), MAP)
    check(GUIDE.read_text(encoding='utf-8') == render(papers, maps), GUIDE)
    print('Verified source plan', [m['index'] for m in maps], 'with upstream' if args.upstream else 'offline')


if __name__ == '__main__':
    main()


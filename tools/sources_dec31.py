"""核对 12 月 31 日新增稿的对象、源码定位表、独立材料和 Lean 变动。"""
import argparse
from collections import Counter
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote

from source_plan import ROOT, check
from sources_dec25 import PIN as OLD, catalogue, URL
from upstream import compare, parse_contents, title_key

PIN = 'a2bbc6fd79ca59f967fa6599169d1e688ca75185'
REPORT = ROOT / 'upstream-2026-12-31.json'
MAP = ROOT / 'plan-765-821.json'
GUIDE = MAP.with_suffix('.md')
LEAN = ROOT.parent / 'openai_math/lean_zh'
DELTA = LEAN / 'delta-2026-12-31.json'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(paths):
    return ('\n'.join(sorted(paths)) + '\n').encode('utf-8')


def lean_paths(delta):
    paths = gzip.decompress((LEAN / delta['added_paths']).read_bytes())
    check(digest(paths) == delta['added_paths_sha256'], '新增 Lean 路径摘要')
    prev = json.loads((LEAN / delta['prior_revisions']).read_bytes())
    base = gzip.decompress((LEAN / 'paths.txt.gz').read_bytes())
    check(digest(base) == prev['paths_sha256'] and prev['to_commit'] == OLD, 'Lean 旧底本')
    before = set(base.decode().splitlines())
    added = set(paths.decode().splitlines())
    check(len(before) == delta['previous_count'] == 256818 and
          len(added) == delta['added'] == 93268 and encode(added) == paths and
          len(added | before) == delta['new_count'] == 350086 and
          digest(encode(added | before)) == delta['paths_sha256'], 'Lean 增量')
    revisions = {r['path'] for r in delta['revisions']}
    check((delta['from_commit'], delta['to_commit']) == (OLD, PIN)
          and len(revisions) == len(delta['revisions']) == delta['changed'] == 62
          and revisions <= before and delta['removed'] == 0, 'Lean 修订范围')
    check(set(delta['tracked_revisions']) <= revisions and
          len(set(delta['tracked_revisions'])) == 5, '在册 Lean 旧稿')
    return before, added


def validate(report, data, rows):
    check((report['previous'], report['current']) == (OLD, PIN), '增量底本')
    papers = report['added_manuscripts']
    check([o['index'] for o in papers] == list(range(765, 822)), '新稿编号')
    check(Counter(o['family_id'] for o in papers) ==
          {158: 2, 388: 5, 389: 39, 390: 6, 391: 5}, '组别')
    check(sum(o['pdf_pages'] for o in papers) == 25576, '预印本页数')
    for k in ('pdf_blob', 'main_blob', 'source_dir', 'pdf_path'):
        check(len(set(o[k] for o in papers)) == len(papers), k)
    check(len(set(title_key(o['title_en']) for o in papers)) == 57, '题名重复')
    priority = [o['index'] for o in sorted(
        papers, key=lambda o: (-int(o['edition'][-2:]), o['pdf_pages'], o['index']))]
    check(report['priority'] == priority and priority[:2] == [804, 796], '优先序')
    check(data['commit'] == PIN and len(data['papers']) == 57, '定位表')
    for o, loc in zip(papers, data['papers'], strict=True):
        n = o['index']
        row = rows[n-1]
        check(row[0] == str(n) and row[2] == o['title_en'] and
              unquote(row[5]) == URL + PIN + '/' + o['pdf_path'], str(n))
        src = {x['path']: x for x in o['files']}
        check(len(src) == o['source_files'] == len(o['files']) and
              all(p.startswith(o['source_dir'] + '/') for p in src) and
              src[o['pdf_path']]['sha'] == o['pdf_blob'] and
              src[o['next_source']]['sha'] == o['main_blob'], str(n))
        check(loc['index'] == n and loc['main'] == o['next_source'] and
              set(loc['tex']) == {p for p in src if p.endswith('.tex')}, '分卷源码')
        for name, tex in loc['tex'].items():
            check(tex['sha'] == src[name]['sha'] and tex['lines'] > 0, name)
            for hits in tex['positions'].values():
                check(hits == sorted(set(hits)) and all(1 <= i <= tex['lines'] for i in hits),
                      name + ' 行号')
        main = loc['tex'][o['next_source']]
        pos = main['positions']
        check(main['lines'] == o['main_lines'] and all(len(pos[k]) == 1 for k in
              ['title', 'author', 'date', 'document', 'abstract', 'end_abstract', 'end_document']),
              '主文件边界 ' + str(n))
        check(pos['document'] < pos['abstract'] < pos['end_abstract'] < pos['end_document'],
              '摘要位置')
    extra = report['guide']
    check(not extra['counted'] and extra['pages'] == 36 and len(extra['files']) == 4 and
          data['guide']['lines'] > 0 and data['guide']['sha'] ==
          next(x['sha'] for x in extra['files'] if x['path'].endswith('guide.tex')), '指南')
    annex = report['companion']
    check(annex['parent'] == 818 and not annex['counted'] and
          annex['source'] in papers[818-765]['files'] and
          annex['source']['path'].endswith('/finite-calculations.tex'), '第 818 篇独立附稿')
    files = [f for o in papers for f in o['files']] + extra['files']
    check(len(files) == len({f['path'] for f in files}) == report['added_files'] == 291,
          '新增文件')
    check(sum('/verification/' in f['path'] for f in files) == 34, '验证目录')
    return files


def locate(blob, sha):
    lines = blob.decode('utf-8-sig').splitlines()
    patterns = dict(title=r'title\b', author=r'author\b', date=r'date\b',
                    document=r'begin\{document\}', end_document=r'end\{document\}',
                    abstract=r'begin\{abstract\}', end_abstract=r'end\{abstract\}',
                    parts=r'part\b', sections=r'(?:section|Block)\b',
                    inputs=r'(?:input|include)\b', figures=r'begin\{figure\*?\}',
                    tables=r'begin\{table\*?\}', appendix=r'appendix\b',
                    bibliography=r'begin\{thebibliography\}', end_bibliography=r'end\{thebibliography\}')
    positions = {}
    for k, pattern in patterns.items():
        rx = re.compile(r'^\s*\\' + pattern)
        hits = [i for i, line in enumerate(lines, 1) if rx.match(line)]
        if hits:
            positions[k] = hits
    return dict(sha=sha, lines=len(lines), positions=positions)


def rescan(repo, report, delta):
    import fitz

    def git(*args, stdin=None):
        return subprocess.check_output(['git', '--no-replace-objects', '-C', str(repo), *args],
                                       input=stdin)

    def snapshot(commit):
        tree = {}
        for rec in git('ls-tree', '-rz', commit).split(b'\0'):
            if rec:
                meta, name = rec.split(b'\t', 1)
                if meta.split()[1] == b'blob':
                    tree[name.decode()] = meta.split()[2].decode()
        return tree

    def peer(commit, tree):
        contents = git('show', commit + ':CONTENTS.md').decode('utf-8-sig')
        return parse_contents(contents), {p: v for p, v in tree.items() if p.startswith('preprints/')}

    before, after = snapshot(OLD), snapshot(PIN)
    prior = {unquote(r[5].split('/' + OLD + '/')[1]): dict(id=r[0], title=r[2])
             for r in catalogue(764)}
    old, new = peer(OLD, before), peer(PIN, after)
    diff = compare(prior, old, new)
    papers = report['added_manuscripts']
    expected = {x['pdf_path']: ['new'] for x in papers}
    check(diff['listed'] == 821 and
          {x['path']: x['changes'] for x in diff['review']} == expected and
          [k for k in new[0] if k not in old[0]] == list(expected), '新增稿排重与顺序')
    check(all(new[0][p['pdf_path']]['title'] == p['title_en'] for p in papers), '题名')
    check(old[1].items() <= new[1].items(), '原有预印本发生变动')
    vp = report['legacy_vp']
    check(before[vp['path']] == vp['old_blob'] == after[vp['path']] == vp['blob'], 'VP 旧稿')
    files = [f for o in papers for f in o['files']] + report['guide']['files']
    check(new[1].keys() - old[1].keys() == {f['path'] for f in files} and
          not ({f['sha'] for f in files} & set(old[1].values())), '新增文件与旧对象')
    check({p: dict(previous=before.get(p), current=after.get(p))
           for p in before.keys() | after.keys() if '/' not in p and before.get(p) != after.get(p)}
          == report['root_changes'], '根目录')
    base, added = lean_paths(delta)

    def lean(tree):
        return {p[5:]: h for p, h in tree.items() if p.startswith('lean/') and p.endswith('.lean')}

    prev, cur = lean(before), lean(after)
    check(prev.keys() == base and cur.keys() == base | added and
          [dict(path=p, old=prev[p], new=cur[p]) for p in sorted(base) if prev[p] != cur[p]]
          == delta['revisions'], '上游 Lean 文件差异')
    check(git('rev-parse', PIN + ':lean').decode().strip() == delta['tree'], 'Lean 树')
    for name, rev in delta['dependencies'].items():
        check(dict(old=before['lean/' + name], new=after['lean/' + name]) == rev, name)
    trees = git('ls-tree', '-rdz', PIN, '--', 'preprints').split(b'\0')
    folder = {r.split(b'\t', 1)[1].decode(): r.split()[2].decode() for r in trees if r}
    records = files + report['root_files']
    raw = io.BytesIO(git('cat-file', '--batch', stdin=''.join(f['sha'] + '\n' for f in records).encode()))
    texts, pdfs = {}, {}
    for f in records:
        path, sha, size = f['path'], f['sha'], f['size']
        check(after[path] == sha and raw.readline().decode() == f'{sha} blob {size}\n', path)
        blob = raw.read(size)
        check(raw.read(1) == b'\n' and digest(blob) == f['sha256'] and
              hashlib.sha1(b'blob %d\0' % size + blob).hexdigest() == sha, path)
        if path.endswith('.tex'):
            texts[path] = locate(blob, sha)
        if path.endswith('.pdf'):
            with fitz.open(stream=blob, filetype='pdf') as pdf:
                pdfs[path] = (len(pdf), len(pdf.get_toc()))
    check(raw.read() == b'' and pdfs['overview.pdf'][0] == 43, '总览')
    result = []
    for o in papers:
        check(folder[o['source_dir']] == o['source_tree'] and
              pdfs[o['pdf_path']] == (o['pdf_pages'], o['bookmarks']), o['index'])
        result.append(dict(index=o['index'], main=o['next_source'],
                           tex={f['path']: texts[f['path']] for f in o['files']
                                if f['path'].endswith('.tex')}))
    guide = next(f['path'] for f in report['guide']['files'] if f['path'].endswith('guide.tex'))
    check(pdfs[guide[:-3] + 'pdf'][0] == report['guide']['pages'], '指南页数')
    return dict(commit=PIN, papers=result, guide=texts[guide], overview=texts['overview.tex'])



def markdown(report, data):
    rows = [
        '# 12 月 31 日新增的 57 篇论文',
        '',
        f'[上游目录]({URL}{PIN}/CONTENTS.md) · [对象和校验值]({REPORT.name}) · '
        f'[TeX 文件与行号]({MAP.name}) · [当前状态](catalogue-821.csv)',
        '',
        '新增英文原稿共 25,576 页。序号沿用原 764 篇目录，按新作在上游目录中的次序追加。'
        '翻译优先处理版本日期较新的稿件，同日先处理页数较少的稿件。'
        '表中顺序为登记时的计划，中文工作题名及原稿页数均不表示已译完。'
        '每篇从主文件第 1 行核对导言区，随后按源码次序逐段处理。行号从 1 开始。',
        '',
        '第 765、766 篇采用多文件结构。第 765 篇另有 34 份验证材料，登记对象不代表已复算。'
        '第 817–821 篇以 \\Block 标节。定位表记录行首命令及各分文件，不能替代正文覆盖检查。',
        '',
        '|编号|顺序|版本日|工作题名与英文原稿|页数|TeX 文件数|主文件行数|摘要起止行|',
        '|---:|---:|:---|:---|---:|---:|---:|---:|',
    ]
    for paper, rec in zip(report['added_manuscripts'], data['papers'], strict=True):
        n = paper['index']
        src = rec['tex'][rec['main']]
        pos = src['positions']
        rows.append(f"|{n}|{report['priority'].index(n)+1}|{paper['edition']}|"
                    f"[{paper['title_zh']}]({URL}{PIN}/{rec['main']})|{paper['pdf_pages']}|"
                    f"{len(rec['tex'])}|{src['lines']}|{pos['abstract'][0]}–{pos['end_abstract'][0]}|")
    guide = next(f['path'] for f in report['guide']['files'] if f['path'].endswith('guide.tex'))
    annex = report['companion']['source']['path']
    extra = data['papers'][818 - 765]['tex'][annex]
    rows += [
        '', '## 单列材料', '',
        f"- [算术张量曲线阅读指南]({URL}{PIN}/{guide})共 36 页，源码 {data['guide']['lines']:,} 行。"
        "与同组 39 篇论文分别登记。",
        f"- [第 818 篇独立附稿]({URL}{PIN}/{annex})共 {extra['lines']:,} 行。"
        "单独编译，需另行核对附带的程序。",
        f"- [修订版总览]({URL}{PIN}/overview.tex)共 43 页，源码 {data['overview']['lines']:,} 行。",
        '',
        '上述材料均从第 1 行另起，不计作在列论文。原第 753 篇两版及第 338 篇断点继续保留。'
        '第 712–748 篇全部在计划内。《VP 与 VNP 不同》另列。', '',
    ]
    return '\n'.join(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, help='包含两次固定提交的上游 Git 目录')
    parser.add_argument('--create', action='store_true', help='仅在定位表不存在时创建')
    args = parser.parse_args()
    report = json.loads(REPORT.read_bytes())
    delta = json.loads(DELTA.read_bytes())
    lean_paths(delta)
    rows = catalogue(821)
    if args.upstream:
        scanned = rescan(args.upstream, report, delta)
        validate(report, scanned, rows)
        if args.create:
            check(not MAP.exists() and not GUIDE.exists(), '定位表已存在')
            with MAP.open('x', encoding='utf-8', newline='\n') as out:
                json.dump(scanned, out, ensure_ascii=False, indent=2)
                out.write('\n')
            with GUIDE.open('x', encoding='utf-8', newline='\n') as out:
                out.write(markdown(report, scanned))
        check(scanned == json.loads(MAP.read_bytes()), '定位表与实际原稿不符')
    else:
        check(not args.create, '创建定位表须有上游仓库')
    data = json.loads(MAP.read_bytes())
    validate(report, data, rows)
    check(GUIDE.read_text(encoding='utf-8') == markdown(report, data), '定位表说明')
    print('57 篇、291 份预印本文件、36 页指南、第 818 篇附稿和 Lean 增量核对通过',
          '（含两次 Git 树和新增文件逐字节核对）' if args.upstream else '（离线记录）')


if __name__ == '__main__':
    main()

"""Promote a reviewed complete PDF already staged in openai_math. See --help."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

import fitz


ROOT = Path(__file__).resolve().parents[1] / 'openai_math'
TITLES = {69: '对数饭高次可加性假设下紧致 Kähler 空间的对数丰沛性',
          70: '半对数典范对数 Calabi–Yau 对的一致指数',71:'紧致 Kähler 四维空间在给定假设下的良好极小模型',72:'特征零情形的对数丰沛性',73:'数值有效伴随除子的极小度量与内部单射性',74:'利用极小度量与移动喷射证明四维簇的非消失性',75:'从伴随除子的约化支集提升截面',76:'Schnell 纤维空间与良好典范模型',77:'一致的对数饭高纤维化与有界的模除子分母'}
STATE = 'handoff_state.json'
PUB = 'math_translation/publication_manifest.json'
GUIDES = ['README_接续说明.txt', '新对话接续提示词.txt']


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as file:
        return hashlib.file_digest(file, 'sha256').hexdigest()


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()


def links_and_pages(path):
    with fitz.open(path) as doc:
        counts = Counter()
        for page in doc:
            for link in page.get_links():
                kind = link['kind']
                if kind == fitz.LINK_URI:
                    counts['external'] += 1
                else:
                    require(kind in (fitz.LINK_GOTO, fitz.LINK_NAMED) and 0 <= link['page'] < len(doc),
                            f'{path}: invalid internal link on page {page.number+1}')
                    counts['internal'] += 1
        return len(doc), len(doc.get_toc()), counts


def source(root, row, fixed):
    index = row['sequence']
    path = root/f'math_translation/qa/{index:04d}/source_provenance.json'
    if not path.exists():
        return None
    data = json.loads(path.read_text())
    require(data['source_commit'] == fixed == row['source_commit'] and data['index'] == index and
            data['source_repo_dir'] == row['source_dir'], f'provenance mismatch for {index}')
    directory = root/data['source_dir']
    expected = {Path(item['path']).relative_to(row['source_dir']).as_posix(): item['sha']
                for item in row['source_files']}
    found = {}
    for item in data['source_files']:
        origin = root/item['path']
        key = origin.relative_to(directory).as_posix()
        b = origin.read_bytes()
        blob = hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
        require(hashlib.sha256(b).hexdigest() == item['sha256'] and item['git_blob_sha'] == blob,
                f'bad source hash: {origin}')
        found[key] = blob
    require(found == expected and len(found) == data['source_file_count'] == len(data['source_files']) and
            digest(root/data['source_pdf']) == data['source_pdf_sha256'], f'incomplete original paper {index}')
    return data


def next_item(root, row, fixed):
    i = row['sequence']
    prepared = source(root, row, fixed)
    status = row['status']
    item = dict(index=i, title_en=row['title_en'], source_commit=fixed,
                source_dir=f'math_translation/original/{i:04d}', source_repo_dir=row['source_dir'],
                source_repo_pdf=row['pdf_path'], planned_translation_dir=f'math_translation/translated/{i:04d}')
    item.update(prepared or {})
    if row.get('draft_pdf') or status == 'translation_in_progress':
        require(prepared and row.get('draft_pdf') and row.get('next_source_location'),
                f'cannot reconstruct partial paper {i} from catalog')
        item.update({k: row[k] for k in ['draft_pdf','draft_pages','next_source_location','title_zh',
                                         'translation_coverage'] if k in row})
        item.update(draft_pdf_sha256=digest(root/item['draft_pdf']), draft_pdf_pages=item.get('draft_pages'),
                    translated_coverage=item.get('translation_coverage'), translated_source_dir=item['planned_translation_dir'],
                    translated_entrypoint=item['planned_translation_dir']+'/main.tex', translation_started=True)
        loc = item['next_source_location']
    elif prepared:
        entry = root/prepared['source_entrypoint']
        rel = entry.relative_to(root/prepared['source_dir']).as_posix()
        abs_line = next((n for n,s in enumerate(entry.read_text().splitlines(),1)
                         if r'\begin{abstract}' in s), None)
        loc = f'{rel} 第 {abs_line} 行，摘要开头' if abs_line else f'{rel} 第 1 行，核对正文入口'
        status = 'source_downloaded_pending_translation'
    else:
        require(status == 'pending', f'catalog says {status}, but provenance absent for {i}')
        loc = row['source_dir'] + '，按固定目录取得原文'
    item.update(source_prepared=bool(prepared), status=status, catalog_status=status,
                translation_started=bool(item.get('translation_started')),
                next_source_location=loc, instruction='从'+loc+'继续。')
    return item


def guide(content, index, previous, latest, record, next_data, total):
    prev = index-1
    status = f'已完成第 001–{index:03d} 篇，剩余 {total-index} 篇。第 {index:03d} 篇 {record["translated_pages"]} 页，最新合订本 {latest["pages"]} 页。'
    content, count = re.subn(r'^已完成第 001[–—-]\d+ 篇，剩余 \d+ 篇。第 \d+ 篇 \d+ 页，最新合订本 \d+ 页。$',
                             status, content, flags=re.M)
    require(count==1,'missing or ambiguous current summary in handoff text')
    content = content.replace(f'第 {prev:03d} 篇终审记录见 math_translation/qa/{prev:04d}/release_review.json。',
                              f'第 {index:03d} 篇终审记录见 {record["qa_dir"]}/release_review.json。')
    content = re.sub(r'^第 '+f'{prev:03d}'+r' 篇完整译本见 [^\n]+$', '第 '+f'{index:03d} 篇完整译本见 '+record['pdf']+'。',content,flags=re.M)
    content = content.replace(previous['path'],latest['path'])
    # Remove just the superseded paper's resume lines, leaving other prose in place.
    lines = [line for line in content.splitlines() if not (
        line.startswith(f'第 {index:03d} 篇 ') and ('个英文原文件' in line or '按固定目录取得原文' in line) or
        line.startswith(f'第 {index:03d} 篇已译') or line.startswith('接续位置为 ') or
        line.startswith(f'节选核验记录见 math_translation/qa/{index:04d}/'))]
    result = '\n'.join(lines).rstrip()+'\n\n'
    n = next_data['index']
    if next_data['source_prepared']:
        result += f'第 {n:03d} 篇 {next_data["title_en"]} 的 {next_data["source_file_count"]} 个英文原文件已与固定目录逐个核对，见 {next_data["source_dir"]}。\n'
    else:
        result += f'第 {n:03d} 篇 {next_data["title_en"]} 须按固定目录取得原文。\n'
    if next_data['translation_started']:
        result += f'第 {n:03d} 篇'+next_data['translation_coverage']+'\n'
    return result+'接续位置为 '+next_data['next_source_location']+'。\n'


def run(args):
    root = args.root.resolve()
    i = args.index
    title = args.title or TITLES[i]
    single = (root/(args.pdf or f'output/{i:03d}_{title.replace(" ","")}_中文全译.pdf')).resolve()
    single_name = single.relative_to(root).as_posix()
    read = lambda path: json.loads((root/path).read_text())
    h = read(STATE)
    catalog_path, progress_path, delivery_path = h['catalog']['path'], h['progress']['path'], h['progress']['delivery_snapshot']
    original = {p:(root/p).read_bytes() for p in [STATE,PUB,catalog_path,progress_path,delivery_path,*GUIDES]}
    cat, progress, delivery, pub = [json.loads(original[p]) for p in [catalog_path,progress_path,delivery_path,PUB]]
    if h['completed_count'] >= i:
        record = next(r for r in h['records'] if r['index']==i)
        require(record['title_zh']==title and record['pdf']==single_name and record['pdf_sha256']==digest(single),
                'different edition already registered; stopped')
        print(f'{i:03d} already published with matching local single PDF; no changes')
        return
    require([r['sequence'] for r in cat]==list(range(1,722)) and
            [r['sequence'] for r in cat if r['status']=='complete']==list(range(1,i)) and
            h['next_index']==i==h['next_item']['index'] and h['completed_count']==progress['finished_papers']==i-1
            and pub['papers'][-1]['sequence']==i-1, 'frontier changed; use latest main')
    require(delivery['deliverables']==pub and [r['sequence'] for r in delivery['papers']]==list(range(1,722)),
            'delivery registry differs from publication or catalog')
    require(all(digest(root/obj['path'])==obj['sha256'] for obj in [h['catalog'],h['progress']]),
            'progress or catalog digest mismatch')
    current, following = cat[i-1:i+1]
    src = source(root,current,h['source_commit'])
    require(src and src['source_pdf_sha256']==h['next_item']['source_pdf_sha256'], 'current source mismatch')
    nxt = next_item(root,following,h['source_commit'])
    previous = pub['combined']
    prev_file = root/previous['path']
    require(previous['sha256']==h['combined']['sha256']==digest(prev_file), 'unexpected previous cumulative PDF')
    with fitz.open(prev_file) as doc:
        require(len(doc)==previous['pages']==h['combined']['pages'], 'previous page count mismatch')
    if args.preflight:
        print(f'preflight OK: first incomplete {i:03d}; previous volume {previous["pages"]} pages; next {nxt["index"]:03d} at {nxt["next_source_location"]}')
        return
    tr = root/f'math_translation/translated/{i:04d}'
    entry = tr/args.entrypoint
    report = f'math_translation/qa/{i:04d}/release_review.json'
    review = read(report)
    sha = digest(single)
    pages,marks,links = links_and_pages(single)
    require(review['index']==i and review.get('complete') is True and review.get('compiled') is True and
            review['source_commit']==src['source_commit'] and review['pdf_sha256']==sha and review['pages']==pages and
            pages>0 and marks>0, 'review and complete single PDF do not match')
    hashes = review['translations_sha256']
    require(entry.relative_to(tr).as_posix() in hashes, 'entry point absent from reviewed source files')
    for name,expected in hashes.items():
        require(digest(tr/name)==expected, f'translation digest mismatch: {name}')
    for name in tr.rglob('*.tex'):
        require(name.relative_to(tr).as_posix() in hashes, f'unreviewed TeX file: {name}')
    with fitz.open(root/src['source_pdf']) as doc:
        source_pages=len(doc)
    sys.path.insert(0,str(root/'tools'))
    from rebuild_combined import merge, verify_cumulative
    target = prev_file.with_name(f'OpenAI_math_中文全译_第001至{i:03d}篇_合订本.pdf')
    # The dry run reads everything except the new cumulative file and never writes.
    if not args.apply:
        print(f'checks OK: single {pages} pages, {marks} bookmarks; combined expected {previous["pages"]+pages}; use --apply')
        return
    with TemporaryDirectory(prefix='math-release-',dir=root) as tempdir:
        work = Path(tempdir)
        temporary=work/target.name
        if target.exists():
            merged = verify_cumulative(prev_file,single,i,title,target)
        else:
            merged = merge(prev_file,single,i,title,temporary)
        require(merged==previous['pages']+pages, 'new cumulative pages inconsistent')
        now=datetime.now(timezone.utc).isoformat(timespec='seconds')
        single_meta=dict(sequence=i,title_zh=title,path=single_name,filename=single.name,pages=pages,bookmarks=marks,
                         internal_links=links['internal'],external_links=links['external'],sha256=sha)
        combined=dict(path=target.relative_to(root).as_posix(),filename=target.name,pages=merged,
                      bookmarks=previous['bookmarks']+marks+1,internal_links=previous['internal_links']+links['internal'],
                      external_links=previous['external_links']+links['external'],sha256=digest(target if target.exists() else temporary))
        pub['previous_combined'].append(previous)
        pub['combined']=combined
        pub['papers'].append(single_meta)
        qa_dir=str(Path(report).parent)
        record=dict(index=i,title_en=current['title_en'],title_zh=title,status='complete',
                    entrypoint=entry.relative_to(root).as_posix(),entrypoint_sha256=digest(entry),
                    translation_dir=tr.relative_to(root).as_posix(),pdf=single_name,pdf_sha256=sha,
                    source_dir=src['source_dir'],source_repo_dir=src['source_repo_dir'],source_pdf=src['source_pdf'],
                    source_pdf_sha256=src['source_pdf_sha256'],source_pages=source_pages,translated_pages=pages,
                    qa_dir=qa_dir,evidence_scope=f'译文、结构及版面核验见 {report}。')
        release=dict(status='complete',title_zh=title,original_pages=source_pages,translated_pages=pages,output_pdf=single_name)
        for row in [current,delivery['papers'][i-1]]:
            for key in ('draft_pdf','draft_pages','draft_pdf_pages','draft_pdf_sha256','translation_coverage',
                        'translated_coverage','next_source_location'):
                row.pop(key,None)
            row.update(release)
        sources=sorted(p.relative_to(tr).as_posix() for p in tr.rglob('*') if p.is_file())
        current.update(completed_utc=now,completed_tex_files=[x for x in sources if x.endswith('.tex')],
                       completed_bibliography_files=[x for x in sources if x.endswith('.bib') or Path(x).name in ('references.tex','bibliography.tex')],
                       validation=dict(compiled=True,visual_review=review.get('all_pages_visually_reviewed') is True,
                                       complete_document=True,math_and_references_checked=bool(review.get('formulas_checked') or review.get('formula_counts') or review.get('math_and_references_checked')),
                                       independent_proof_verification=review.get('independent_proof_verification') is True,report=report))
        for row in [following,delivery['papers'][i]]:
            row.update(status=nxt['status'],next_source_location=nxt['next_source_location'])
        complete=[r['sequence'] for r in cat if r['status']=='complete']
        fields=dict(finished_papers=i,active_batch=[i+1],next_sequence=i+1,last_updated_utc=now,
                    remaining_current_catalog_papers=len(cat)-i,completed_sequences=complete,next_paper=following['title_en'],
                    total_translated_pdf_pages=merged,combined_pdf=combined,next_source_location=nxt['next_source_location'])
        progress.update(fields)
        delivery.update(fields,deliverables=pub)
        h.update(completed_count=i,remaining_count=len(cat)-i,completed_indices=complete,next_index=i+1,
                 next_title=following['title_en'],next_source_prepared=nxt['source_prepared'],next_item=nxt,
                 combined=dict(pdf=combined['path'],pages=merged,sha256=combined['sha256']),updated_utc=now)
        h['records'].append(record)
        preserved=h['preserved_scope']
        preserved.update(completed_translation_indices=sorted(set(preserved['completed_translation_indices'])|{i}),
                         prepared_original_indices=sorted(set(preserved['prepared_original_indices'])|({i,i+1} if nxt['source_prepared'] else {i})),
                         partial_translation_indices=sorted((set(preserved.get('partial_translation_indices',[]))-{i})|({i+1} if nxt['translation_started'] else set())))
        h['evidence_scope'][f'paper_{i:03d}_review']=report
        payload={catalog_path:json_bytes(cat),progress_path:json_bytes(progress),delivery_path:json_bytes(delivery),PUB:json_bytes(pub)}
        for path,tag in [(catalog_path,'catalog'),(progress_path,'progress')]:
            h[tag]['sha256']=hashlib.sha256(payload[path]).hexdigest()
        for name in GUIDES:
            payload[name]=guide(original[name].decode(),i,previous,combined,record,nxt,len(cat)).encode()
        payload[STATE]=json_bytes(h)
        for n,(name,data) in enumerate(payload.items()):
            (work/str(n)).write_bytes(data)
        require(all((root/p).read_bytes()==b for p,b in original.items()),'publication state changed during verification')
        if temporary.exists():
            require(not target.exists(),'another new volume has appeared; rerun')
            temporary.replace(target)
        # This working tree will be published in one Git commit. Restore metadata if a rename fails.
        written=[]
        try:
            for n,name in enumerate(payload):
                (work/str(n)).replace(root/name)
                written.append(name)
        except BaseException:
            for name in reversed(written):
                (root/name).write_bytes(original[name])
            raise
        print(f'paper {i:03d}: {pages} pages; volume {merged} pages; next {i+1:03d} at {nxt["next_source_location"]}')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=ROOT)
    parser.add_argument('--index',type=int,choices=range(69,722),required=True)
    parser.add_argument('--title',help='Chinese display title (defaults available for 069 and 070)')
    parser.add_argument('--pdf',help='full single PDF path relative to openai_math or absolute inside it')
    parser.add_argument('--entrypoint',default='main.tex',help='TeX entry point relative to translated/NNNN/')
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--preflight',action='store_true',help='check current frontier and both source provenance records only')
    group.add_argument('--apply',action='store_true',help='build or verify the cumulative volume and write updated metadata')
    args=parser.parse_args()
    fd=os.open(args.root,os.O_RDONLY)
    try:
        fcntl.flock(fd,fcntl.LOCK_EX if args.apply else fcntl.LOCK_SH)
        run(args)
    finally:
        os.close(fd)

"""校验续译目录及单篇文件。Python 3.11+，不需要第三方模块。"""
import csv, hashlib, json
if __package__:
    from . import binding
else:
    import binding
from pathlib import Path
root=Path(__file__).resolve().parent
def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()
def check(value, message):
    if not value:
        raise ValueError(message)
def load(p):
    return json.loads((root/p).read_text(encoding='utf-8'))
def verify():
    sums=(root/'SHA256SUMS').read_text(encoding='utf-8').splitlines()
    for line in sums:
        expected,rel=line.split('  ',1)
        p=(root/rel).resolve()
        check(root in p.parents and digest(p)==expected,rel)
    state=load('progress.json')
    page=state['base']['pages']+1
    published=binding.numbering(state)
    for row in state['papers']:
        index=row['index']
        check(row['first']==page, str(index))
        check(digest(root/row['pdf'])==row['pdf_sha256'],row['pdf'])
        check(digest(root/row['original'])==row['original_sha256'],row['original'])
        page+=row['translated_pages']
        check(page==row['last']+1,str(index))
        review=load(row['review'])
        for name,h in review.get('translations_sha256',{}).items():
            check(digest((root/row['entrypoint']).parent/name)==h,name)
    check(page-1==state['pages']==load('combined-check.json')['pages'],'pages')
    report=load('combined-check.json')
    check(state['combined_pdf_sha256']==report['sha256'],'combined sha256')
    check(report['bookmarks_match'] and report['page_text_size_link_rectangles_and_destinations_match'],'combined')
    check(report['previous_sha256']==state['base']['sha256'] and report['previous_pages']==state['base']['pages'] and len(report['appended'])==len(state['papers']),'previous')
    binding.check_rows(state,report)
    if state['next_index']<=state['current_total']:
        nxt=load(f"next-{state['next_index']}.json")
        check(state['next_index']==nxt['sequence'] and state['next_english']==nxt['title_en']
              and state['next_source'] in {x['path'] for x in nxt['source_files']},'next')
    for item in state['supplements']:
        check(item['counted'] is False and item['index']==123,item['id'])
        for field in ('original','pdf'):
            check(digest(root/item[field])==item[field+'_sha256'],item[field])
        review=load(item['review'])
        check(item['translated_pages']==review['chinese_pages'],item['id'])
        for name,h in review['translations_sha256'].items():
            check(digest((root/item['entrypoint']).parent/name)==h,name)
    for i in published[122:]:
        directory=root/'original'/f'{i:04d}'
        index=load(f'qa/{i:04d}/source_provenance.json')
        for item in index['source_files']:
            src=directory/item['path'].removeprefix(index['source_dir']+'/')
            data=src.read_bytes()
            check(hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest()==item['sha'],str(src))
    with (root/state['catalogue']).open(encoding='utf-8-sig') as f:
        data=list(csv.reader(f))[1:]
    check([x[0]for x in data]==[str(i) for i in range(1,state['current_total']+1)]+['VP'],'catalogue')
    check(len({x[5]for x in data})==state['current_total']+1,'sources')
    # Historical views have their own pinned URLs but the same progress and numbering.
    prefix='https://github.com/openai/math/blob/'
    check(all(len(x)==8 and x[5].startswith(prefix+state['current_commit']+'/preprints/') for x in data),'pin')
    for view in state['catalogue_snapshots']:
        n=view['total']
        with (root/view['catalogue']).open(encoding='utf-8-sig',newline='') as legacy:
            snapshot=list(csv.reader(legacy))[1:]
        check(len(snapshot)==n+1 and snapshot[-1][0]=='VP',view['catalogue'])
        for prev,cur in zip(snapshot,data[:n]+[data[-1]],strict=True):
            check(prev[:5]+prev[6:]==cur[:5]+cur[6:] and
                  prev[5]==cur[5].replace(state['current_commit'],view['commit']),prev[0])
    current=state['current_commit']
    total=state['current_total']
    review=state['upstream_review']
    while review:
        change=load(review)
        check(change['current']==current and change['current_total']==total,'catalogue pin')
        check(change['previous_total']<total and [x['index'] for x in change['added_manuscripts']]==
              list(range(change['previous_total']+1,total+1)),'added numbering')
        for item in change['added_manuscripts']:
            row=data[item['index']-1]
            check(row[2]==item['title_en'] and row[5].endswith('/'+item['pdf_path']),'added source')
            if 'files' in item:
                objects={x['path']:x['sha'] for x in item['files']}
                check(len(objects)==len(item['files'])==item['source_files'] and
                      objects[item['pdf_path']]==item['pdf_blob'] and
                      objects[item['next_source']]==item['main_blob'],row[0])
        review=change.get('previous_review')
        total,current=change['previous_total'],change['previous']
    check(total==748 and current==state['catalogue_snapshots'][0]['commit'],'original scope')
    check([x[0] for x in data if x[4]=='全文已译']==list(map(str,sorted(published))),'scope')
    check(all(data[i-1][4]=='待译' for i in state.get('deferred_indices',[])),'deferred')
    check(state['baseline_remaining']==state['baseline_total']-sum(
        data[i-1][1].isdigit() for i in published),'baseline')
    for r in state['papers']:
        line=data[r['index']-1]
        check(line[4]=='全文已译',line[0])
        if r['index']>=124: check(line[3]==r['title_zh'],line[0])
    check(all(line[0]==line[1] for line in data[:128]),'alignment')
    print('OK',len(sums),'files,',state['completed_count'],'published manuscripts,',state['pages'],'pages')
if __name__=='__main__': verify()

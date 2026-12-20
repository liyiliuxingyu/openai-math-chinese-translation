"""合并给定基线与后续中文单行本，逐页验证文本、版心尺寸及链接位置与目标。"""
from pathlib import Path
import fitz,hashlib,json,sys,os
if __package__:
    from . import binding
else:
    import binding
from concurrent.futures import ProcessPoolExecutor

def sha(p):
    with open(p,'rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def append(old,paper,index,title,toc):
    new = fitz.open(paper)
    offset = len(old)
    added_pages = len(new)
    old.insert_pdf(new, links=False)
    toc.append([1, f"第 {index:03d} 篇　{title}", offset + 1])
    for level, label, page, dest in new.get_toc(False):
        dest = dict(dest)
        bound = dest["page"]
        if dest["kind"] == fitz.LINK_NAMED:
            dest["to"] = dest["to"] * new[bound].transformation_matrix
        dest.update(kind=fitz.LINK_GOTO, page=bound + offset)
        toc.append([level + 1, label, page + offset, dest])
    for page in new:
        target_page = old[offset + page.number]
        for link in page.get_links():
            kind = link["kind"]
            if kind == fitz.LINK_URI:
                target_page.insert_link(dict(kind=kind, uri=link["uri"], **{"from": link["from"]}))
            else:
                dest = link["page"]
                if kind not in (fitz.LINK_NAMED, fitz.LINK_GOTO) or not 0 <= dest < len(new):
                    raise ValueError(f"Unsupported link target on page {page.number + 1}")
                point = link["to"]
                if kind == fitz.LINK_NAMED:
                    point = point * new[dest].transformation_matrix
                target_page.insert_link(dict(kind=fitz.LINK_GOTO, page=dest + offset, to=point,
                                        **{"from": link["from"]}))
    new.close()
    return [offset+1,offset+added_pages]

def verify_page(doc, i, out, start):
    page = doc[i]
    merged = out[start + i]
    if page.get_text() != merged.get_text() or page.rect != merged.rect:
        raise ValueError(f"Page text or size changed on cumulative page {start + i + 1}")
    original_links = page.get_links()
    output_links = merged.get_links()
    if len(original_links) != len(output_links):
        raise ValueError(f"Link count changed on cumulative page {start + i + 1}")
    for before, after in zip(original_links, output_links):
        if before["from"] != after["from"]:
            raise ValueError("Link rectangle changed")
        if before["kind"] == fitz.LINK_URI:
            if before["uri"] != after["uri"]:
                raise ValueError("External link target changed")
        else:
            point = before["to"]
            if before["kind"] == fitz.LINK_NAMED:
                point = point * doc[before["page"]].transformation_matrix
            if (after["kind"] != fitz.LINK_GOTO or after["page"] != before["page"] + start
                    or abs(point - after["to"]) >= 0.1):
                raise ValueError("Internal link destination changed")



def worker(args):
    prefix,path,start,first,end,outfile=args
    with fitz.open(path) as doc,fitz.open(outfile) as out:
        for i in range(first,end):
            verify_page(doc,i,out,start)
    fitz.TOOLS.store_shrink(100)
    return end-first

def combine(previous,singles,target,report,additional=()):
    target=Path(target)
    target.parent.mkdir(parents=True,exist_ok=True)
    base=fitz.open(previous)
    offset=len(base)
    toc=base.get_toc(False)
    ranges=[(0,previous,0,offset)]
    rows=[]
    expected=base.get_toc()
    for n,title,p in singles:
        with fitz.open(p) as doc:
            expected.append([1,f"第 {n:03d} 篇　{title}",len(base)+1])
            expected.extend([[level+1,text,page+len(base)] for level,text,page in doc.get_toc()])
        start,end=append(base,p,n,title,toc)
        ranges.append((n,p,start-1,end-start+1))
        rows.append(dict(index=n,title=title,sha256=sha(p),first=start,last=end))
    base.set_toc(toc)
    ids = list(range(1, rows[0]['index'])) + [r['index'] for r in rows]
    book_title = binding.title(ids)
    base.set_metadata({**base.metadata, 'title': book_title})
    base.save(target,garbage=1,deflate=True,use_objstms=1,compression_effort=75,no_new_id=True)
    base.close()
    with fitz.open(target) as out:
        assert out.metadata['title'] == book_title
        assert out.get_toc()==expected and len(out)==rows[-1]['last']
        print('combined',len(out),'pages',len(expected),'bookmarks', flush=True)
    tasks=[]
    for number,path,start,count in ranges+list(additional):
        tasks.extend((number,path,start,i,min(i+80,count),target) for i in range(0,count,80))
    with ProcessPoolExecutor(max_workers=min(int(os.environ.get('MATH_JOBS','3')),os.cpu_count() or 1)) as e:
        checked=0
        for i,val in enumerate(e.map(worker,tasks)):
            checked+=val
            if i%10==0:print('checked',checked,flush=True)
    assert checked==rows[-1]['last']+sum(x[-1] for x in additional)
    data=dict(previous_sha256=sha(previous),previous_pages=offset,appended=rows,
        pages=rows[-1]['last'],sha256=sha(target),bookmarks=len(expected),bookmarks_match=True,
        page_text_size_link_rectangles_and_destinations_match=True,
        additional_pages_checked_against_single_papers=sum(x[-1] for x in additional),pymupdf=fitz.VersionBind)
    Path(report).write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print('OK',data['pages'],data['sha256'])
    return data

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    plan=json.loads((root/'progress.json').read_text(encoding='utf8'))
    prior=Path(sys.argv[1]) if len(sys.argv)>1 else root.parent/'openai_math'/plan['base']['pdf']
    target=Path(sys.argv[2]) if len(sys.argv)>2 else root/"runtime"/(binding.stem(binding.numbering(plan)) + ".pdf")
    assert not target.exists(), '请选用新的输出文件名'
    report=json.loads((root/'combined-check.json').read_text(encoding='utf8'))
    digest=sha(prior)
    if digest==plan['base']['sha256']:
        start=plan['base']['pages']
    elif digest==json.loads((root/'combined-check-123.json').read_text(encoding='utf8'))['sha256']:
        start=json.loads((root/'combined-check-123.json').read_text(encoding='utf8'))['pages']
    else:
        raise ValueError('起始文件须是经核对的第 112 或 123 篇合订本')
    files=[]
    for r in plan['papers']:
        if r['last']<=start: continue
        paper=root/r['pdf']
        assert sha(paper)==r['pdf_sha256']
        files.append((r['index'],r['bookmark'],paper))
    data=combine(prior,files,target,target.with_suffix('.json'))
    assert data['pages']==plan['pages']
    if digest == plan['base']['sha256']:
        binding.check_rows(plan, data)

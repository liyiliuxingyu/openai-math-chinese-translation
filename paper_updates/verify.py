"""校验续译目录及单篇文件。Python 3.11+，不需要第三方模块。"""
import csv, hashlib, json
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
    for index,row in enumerate(state['papers'],113):
        check(index==row['index'] and row['first']==page, str(index))
        check(digest(root/row['pdf'])==row['pdf_sha256'],row['pdf'])
        check(digest(root/row['original'])==row['original_sha256'],row['original'])
        page+=row['translated_pages']
        check(page==row['last']+1,str(index))
        review=load(row['review'])
        for name,h in review.get('translations_sha256',{}).items():
            check(digest((root/row['entrypoint']).parent/name)==h,name)
    check(page-1==state['pages']==load('combined-check.json')['pages'],'pages')
    with (root/'catalogue-748.csv').open(encoding='utf-8-sig') as f:
        data=list(csv.reader(f))[1:]
    check([x[0]for x in data]==[str(i) for i in range(1,749)]+['VP'],'catalogue')
    check(len({x[5]for x in data})==749,'sources')
    check(sum(x[4]=='全文已译' for x in data)==state['completed_count'],'scope')
    print('OK',len(sums),'files,',state['completed_count'],'published manuscripts,',state['pages'],'pages')
if __name__=='__main__': verify()

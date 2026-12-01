#!/usr/bin/env python3
"""Apply only documented typography changes after all draft pages were viewed."""
from pathlib import Path
import hashlib,json,shutil
ROOT=Path(__file__).resolve().parent;QA=ROOT/'qa/0015';DST=ROOT/'translated/0015'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
OLD='78abbe33ef14fe551a0409bae00bd8e18ff21af0832b5e6fd5050bf3371786f9'
assert sha(DST/'main.pdf')==OLD
for name in ['render_manifest.json','visual_review_a.json','visual_review_b.json','visual_review_c.json']:
    p=QA/name;assert p.exists();shutil.copy2(p,p.with_name(p.stem+'_before_layout.json'))
shutil.copy2(DST/'main.pdf',QA/'before_layout.pdf')
changes={
 'sections/02-local.tex':[(r'相同解释',r'\mbox{相同解释}')],
 'sections/04-support.tex':[(r'实现该特殊化。',r'实现\mbox{该特殊化}。'),(r'其亏格界则只依赖于 $X$。',r'其亏格界则\mbox{只依赖于 $X$}。')],
 'sections/06-good-functions.tex':[(r'上述每个和都是良好的。',r'上述每个和都是\mbox{良好的}。')],
 'sections/07-field.tex':[
    (r'一个真除子赋值 \(v\)，满足',r'一个真除子赋值 \(v\)，\mbox{满足}'),
    (r'加入生成元。',r'加入\mbox{生成元}。'),
    (r'\ref{lem:cofinite-rational}因而给出',r'\ref{lem:cofinite-rational}\mbox{因而给出}'),
    (r'有限例外不再产生影响。',r'有限例外不再产生\mbox{影响}。')],
 'main.tex':[("\\clearpage\n\\input{references}","\\input{references}")],
}
records=[]
for rel,edits in changes.items():
    p=DST/rel;before=p.read_text();after=before;before_sha=sha(p)
    for old,new in edits:
        assert after.count(old)==1,(rel,old);after=after.replace(old,new)
    reverse=after
    for old,new in reversed(edits):
        assert reverse.count(new)==1,(rel,new);reverse=reverse.replace(new,old)
    assert reverse==before
    p.write_text(after)
    records.append({'file':rel,'before_sha256':before_sha,'after_sha256':sha(p),'changes':[{'original_fragment':old,'translated_fragment':new,'count':1} for old,new in edits],'exact_inverse_restores_previously_reviewed_file':True})
generator=ROOT/'translate_0015_root.py';s=generator.read_text();old,new=changes['main.tex'][0];assert s.count(old)==1;generator.write_text(s.replace(old,new))
(QA/'visual_layout_revisions.json').write_text(json.dumps({'draft_pdf_sha256':OLD,'purpose':'Keep Chinese words intact at line breaks and allow references to follow the proof without an almost-empty forced page. No source prose or mathematics removed or changed.','files':records,'references_layout_audit':'reference_translation_audit.json'},ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'modified_files':[x['file'] for x in records],'all_edits_exactly_reversible':True},ensure_ascii=False))

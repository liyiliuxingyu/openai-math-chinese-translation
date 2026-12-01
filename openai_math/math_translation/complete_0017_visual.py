#!/usr/bin/env python3
"""Collect actual complete-page visual reviews against the final PDF hashes."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
ROOT=Path(__file__).resolve().parent
QA=ROOT/'qa/0017'
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
validation=read(QA/'final_validation.json')
pdf_sha=sha(ROOT/'translated/0017/paper.pdf')
assert pdf_sha==validation['standalone']['sha256']
render=read(QA/'render_manifest.json')
assert render['pdf_sha256']==pdf_sha and render['page_count']==validation['standalone']['pages']
coverage=[];reports=[]
for suffix in ['a','b','c']:
    p=QA/f'visual_review_{suffix}.json';r=read(p)
    assert r['result']=='pass' and r['pdf_sha256']==pdf_sha
    assert not r.get('unresolved_issues',[])
    actual=[]
    for row in r['pages']:
        n=row['page']
        assert row['result']=='pass' and row.get('actually_viewed') is True
        assert sha(QA/f'page_{n}.png')==row['png_sha256']
        assert render['pages'][n-1]['png_sha256']==row['png_sha256']
        actual.append(n)
    coverage+=actual
    reports.append({'file':p.name,'sha256':sha(p),'pages':actual,'result':'pass'})
assert sorted(coverage)==list(range(1,validation['standalone']['pages']+1)) and len(coverage)==validation['standalone']['pages']
root=read(QA/'visual_review_root.json')
assert root['result']=='pass' and root['pdf_sha256']==pdf_sha
for row in root['pages']:
    assert row['result']=='pass' and row.get('actually_viewed') is True
    assert sha(QA/f"page_{row['page']}.png")==row['png_sha256']
combined=read(QA/'combined_visual_review.json')
assert combined['result']=='pass' and combined['pdf_sha256']==validation['combined']['sha256']
assert combined['reviewed_pages']==[1067,1068,validation['combined']['pages']]
for row in combined['pages']:
    assert row['result']=='pass' and row.get('actually_viewed') is True
    assert sha(QA/f"combined_page_{row['page']}.png")==row['png_sha256']
validation['visual_review']={
    'result':'pass','checked_utc':datetime.now(timezone.utc).isoformat(),'pdf_sha256':pdf_sha,
    'pages_actually_viewed':sorted(coverage),'complete_page_count':validation['standalone']['pages'],
    'render_scale':1.4,'render_manifest':'render_manifest.json',
    'reports':reports,'additional_root_report':'visual_review_root.json',
    'additional_root_pages':root['coverage'],'combined_boundary_report':'combined_visual_review.json',
    'combined_pages_actually_viewed':combined['reviewed_pages'],'unresolved_issues':[],
    'scope':'Complete-page rendering, legibility and layout checks; no independent mathematical proof verification.'}
write(QA/'final_validation.json',validation)
print(json.dumps({'all_pages_actually_viewed':validation['standalone']['pages'],'complete_visual_review':'pass','combined_boundary_review':'pass','pdf_sha256':pdf_sha},ensure_ascii=False))

#!/usr/bin/env python3
"""Collect actual complete-page visual reviews against the final PDF hashes."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
ROOT=Path(__file__).resolve().parent
QA=ROOT/'qa/0018'
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
validation=read(QA/'final_validation.json')
pdf_sha=sha(ROOT/'translated/0018/main.pdf')
assert pdf_sha==validation['standalone']['sha256']
render=read(QA/'render_manifest.json')
assert render['pdf_sha256']==pdf_sha and render['page_count']==validation['standalone']['pages']
comparison=read(QA/'layout_render_comparison.json')
assert comparison['after_pdf_sha256']==pdf_sha
before=QA/'drafts/before_layout'
def verify_prior_actual_view(report_name,row):
    n=row['page']
    if n in comparison['unchanged_pages']:
        prior=read(before/report_name)
        old=next(p for p in prior['pages'] if p['page']==n)
        assert old['actually_viewed'] and old['result']=='pass'
        assert old['png_sha256']==row['png_sha256']==sha(before/f'page_{n}.png')
        assert row.get('evidence_basis')=='byte_identical_image_reuse' or row.get('evidence')=='byte_identical_previously_actually_viewed_image'
        assert row.get('originally_viewed_pdf_sha256',row.get('reused_from_pdf_sha256'))==prior['pdf_sha256']
    else:
        assert n in [20,21,25,26]
        assert row.get('evidence_basis')!='byte_identical_image_reuse'
        assert row.get('reopened_in_this_revision') is True or row.get('originally_viewed_pdf_sha256')==pdf_sha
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
        verify_prior_actual_view(p.name,row)
        actual.append(n)
    coverage+=actual
    reports.append({'file':p.name,'sha256':sha(p),'pages':actual,'result':'pass'})
assert sorted(coverage)==list(range(1,validation['standalone']['pages']+1)) and len(coverage)==validation['standalone']['pages']
root=read(QA/'visual_review_root.json')
assert root['result']=='pass' and root['pdf_sha256']==pdf_sha
for row in root['pages']:
    assert row['result']=='pass' and row.get('actually_viewed') is True
    assert sha(QA/f"page_{row['page']}.png")==row['png_sha256']
    verify_prior_actual_view('visual_review_root.json',row)
combined=read(QA/'combined_visual_review.json')
assert combined['result']=='pass' and combined['pdf_sha256']==validation['combined']['sha256']
assert combined['reviewed_pages']==[1091,1092,validation['combined']['pages']]
for row in combined['pages']:
    assert row['result']=='pass' and row.get('actually_viewed') is True
    assert sha(QA/f"combined_page_{row['page']}.png")==row['png_sha256']
validation['visual_review']={
    'result':'pass','checked_utc':datetime.now(timezone.utc).isoformat(),'pdf_sha256':pdf_sha,
    'pages_actually_viewed':sorted(coverage),'complete_page_count':validation['standalone']['pages'],
    'render_scale':1.4,'render_manifest':'render_manifest.json',
    'reports':reports,'additional_root_report':'visual_review_root.json',
    'additional_root_pages':root['coverage'],'combined_boundary_report':'combined_visual_review.json',
    'pages_actually_reopened_after_layout_revision':comparison['changed_pages'],
    'unchanged_image_actual_view_evidence_reused':comparison['unchanged_pages'],
    'reuse_evidence_note':'Every retained PNG is byte-identical to an image actually viewed in the prior pass; changed pages were actually viewed again. No duplicate viewing is claimed for unchanged images.',
    'combined_pages_actually_viewed':combined['reviewed_pages'],'unresolved_issues':[],
    'scope':'Complete-page rendering, legibility and layout checks; no independent mathematical proof verification.'}
write(QA/'final_validation.json',validation)
print(json.dumps({'all_pages_actually_viewed':validation['standalone']['pages'],'complete_visual_review':'pass','combined_boundary_review':'pass','pdf_sha256':pdf_sha},ensure_ascii=False))

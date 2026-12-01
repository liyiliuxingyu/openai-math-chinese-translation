#!/usr/bin/env python3
"""Verify root-group transcription and bind the recorded independent reading."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, re

ROOT = Path(__file__).resolve().parent
QA = ROOT / 'qa/0013'
SOURCE = QA / 'source_parts'
TARGET = ROOT / 'translated/0013'
def read(p): return json.loads(p.read_text())
def write(p,d): p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def proofs(s):
    return [[s.count('\n',0,m.start())+1,s.count('\n',0,m.end())+1]
            for m in re.finditer(r'\\begin\{proof\}.*?\\end\{proof\}',s,re.S)]
spec=importlib.util.spec_from_file_location('checker',ROOT/'scripts/check_translation.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
root_reading=read(QA/'check_root.json')
assert root_reading['result']=='pass' and root_reading['full_coverage']
assert len(root_reading['files'])==6
for row in root_reading['files']:
    rel=row['file']
    assert row['source_sha256']==sha(SOURCE/rel)
    assert row['translation_sha256']==sha(TARGET/rel),rel
    check=checker.compare(SOURCE/rel,TARGET/rel)
    assert check['math_equal'] and check['anchors_equal'] and check['environment_counts_equal'],rel
    assert row['full_proof_source_line_ranges']==proofs((SOURCE/rel).read_text())
    assert row['full_proof_translation_line_ranges']==proofs((TARGET/rel).read_text())
assert sum(len(r['full_proof_source_line_ranges']) for r in root_reading['files'])==13
independent=read(QA/'root_independent_reading.json')
assert independent['result']=='pass' and independent['full_coverage']
assert not independent['unresolved_issues']
expected={'quantitative/02-finite-law.tex','quantitative/03-analytic.tex',
          'quantitative/05-rank-witness.tex','quantitative/06-forest.tex'}
assert {r['file'] for r in independent['files']}==expected
count=0
for row in independent['files']:
    rel=row['file'];src=(SOURCE/rel).read_text();dst=(TARGET/rel).read_text()
    assert row['source_sha256']==sha(SOURCE/rel)
    assert row['translation_sha256']==sha(TARGET/rel),rel
    assert row['source_line_range']==[1,len(src.splitlines())]
    assert row['translation_line_range']==[1,len(dst.splitlines())]
    assert row['full_coverage'] and row['all_proofs_fully_read']
    assert row['source_proof_line_ranges']==proofs(src)
    assert row['translation_proof_line_ranges']==proofs(dst)
    count+=len(proofs(src))
assert count==17
write(QA/'semantic_review_root.json',independent)
candidates=[]
for p in sorted(TARGET.rglob('*.tex')):
    text=re.sub(r'(?m)^%.*$','',p.read_text())
    text=checker.MATH.sub('',text)
    for line in text.splitlines():
        for m in re.finditer(r'(?<![A-Za-z])[A-Za-z]+(?:[ \t]+[A-Za-z]+){3,}',line):
            candidates.append({'file':str(p.relative_to(TARGET)),'text':m.group(),'line':line})
write(QA/'english_scan_candidates.json',candidates)
print(json.dumps({'root_proofs':13,'independently_reviewed_files':4,
                  'independently_reviewed_proofs':count,'english_candidates':candidates},ensure_ascii=False))

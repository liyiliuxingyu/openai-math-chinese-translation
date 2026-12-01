#!/usr/bin/env python3
"""Combine exact full-formula language translations without changing the checker."""
from pathlib import Path
from collections import Counter
import importlib.util, json, re
ROOT=Path(__file__).resolve().parent
QA=ROOT/'qa/0012'; SOURCE=QA/'source_parts'; TARGET=ROOT/'translated/0012'
def read(p):return json.loads(p.read_text())
entries=read(QA/'root_math_text_translations.json')['entries']
for r in read(QA/'check_a.json')['math_text_translations']:
    entries.append({'file':'sections/analytic.tex','source_math':r['source_formula'],
                    'translated_math':r['translation_formula'],'count':1,
                    'replacements':[{'original_fragment':x['source'],'translated_fragment':x['translation'],'count':x['occurrences']}
                                    for x in r['text_mappings']]})
for r in read(QA/'math_text_translations_b.json')['mappings']:
    entries.append({'file':r['file'],'source_math':r['source_formula'],'translated_math':r['translation_formula'],'count':1,
                    'replacements':[{'original_fragment':r'{\rm admissible}','translated_fragment':r'\text{容许}','count':1}]})
spec=importlib.util.spec_from_file_location('checker',ROOT/'scripts/check_translation.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
def full_math(s):return Counter(re.sub(r'\s+','',checker.body(m)) for m in checker.MATH.finditer(s))
raw_different_count=0
for row in entries:
    src=(SOURCE/row['file']).read_text();dst=(TARGET/row['file']).read_text()
    old,new=row['source_math'],row['translated_math']
    assert src.count(old)==dst.count(new)==row['count'],row['file']
    changed=old
    for sub in row['replacements']:
        assert changed.count(sub['original_fragment'])==sub['count']
        changed=changed.replace(sub['original_fragment'],sub['translated_fragment'])
    assert changed==new
    row['public_checker_raw_difference']=(checker.canonical_math(checker.body(checker.MATH.fullmatch(old)))!=
                                          checker.canonical_math(checker.body(checker.MATH.fullmatch(new))))
    raw_different_count+=int(row['public_checker_raw_difference'])*row['count']
for p in SOURCE.rglob('*.tex'):
    rel=str(p.relative_to(SOURCE));s=p.read_text()
    for row in entries:
        if row['file']==rel:s=s.replace(row['source_math'],row['translated_math'])
    assert full_math(s)==full_math((TARGET/rel).read_text()),rel
report={'result':'pass','formula_count':len(entries),
        'condition_count':sum(sum(x['count'] for x in r['replacements'])*r['count'] for r in entries),
        'public_checker_raw_differing_formulas':raw_different_count,
        'all_mathematical_bodies_equal_after_only_documented_text_translations_and_whitespace_normalization':True,
        'checker_modified':False,'entries':entries}
assert report['formula_count']==19 and report['condition_count']==23 and raw_different_count==13
(QA/'all_math_text_translations.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='entries'},ensure_ascii=False))

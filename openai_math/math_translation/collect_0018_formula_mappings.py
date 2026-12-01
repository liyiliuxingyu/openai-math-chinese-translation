#!/usr/bin/env python3
"""Verify complete formulas using only explicitly recorded language replacements."""
from pathlib import Path
from collections import Counter
import importlib.util, json, re

ROOT = Path(__file__).resolve().parent
QA = ROOT / 'qa/0018'
SOURCE = QA / 'source_parts'
TARGET = ROOT / 'translated/0018'
def read(p): return json.loads(p.read_text())
spec = importlib.util.spec_from_file_location('checker', ROOT / 'scripts/check_translation.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
def full_math(s):
    return Counter(re.sub(r'\s+', '', checker.body(m)) for m in checker.MATH.finditer(s))

entries = read(QA / 'root_math_text_translations.json')['entries']
entries += read(QA / 'translation_check_a.json')['mathematical_text_translations']['entries']
entries += read(QA / 'math_text_translations_b.json')['entries']
entries += read(QA / 'translation_check_c.json')['math_text_translations']['entries']
seen = set()
raw_different_count = 0
for row in entries:
    key = (row['file'], row['source_math'])
    assert key not in seen, ('duplicate mapping', key)
    seen.add(key)
    src = (SOURCE / row['file']).read_text()
    dst = (TARGET / row['file']).read_text()
    old, new = row['source_math'], row['translated_math']
    assert old != new
    assert src.count(old) == dst.count(new) == row['count'], row['file']
    changed = old
    for sub in row['replacements']:
        assert changed.count(sub['original_fragment']) == sub['count']
        changed = changed.replace(sub['original_fragment'], sub['translated_fragment'])
    assert changed == new, row['file']
    a, b = checker.MATH.fullmatch(old), checker.MATH.fullmatch(new)
    assert a is not None and b is not None, row['file']
    row['public_checker_raw_difference'] = (
        checker.canonical_math(checker.body(a)) != checker.canonical_math(checker.body(b))
    )
    raw_different_count += int(row['public_checker_raw_difference']) * row['count']

for p in SOURCE.rglob('*.tex'):
    if p.name=='references.tex': continue
    rel = str(p.relative_to(SOURCE))
    s = p.read_text()
    for row in entries:
        if row['file'] == rel:
            s = s.replace(row['source_math'], row['translated_math'])
    assert full_math(s) == full_math((TARGET / rel).read_text()), rel
report = {
    'result': 'pass',
    'formula_count': len(entries),
    'formula_occurrences': sum(r['count'] for r in entries),
    'condition_count': sum(sum(x['count'] for x in r['replacements']) * r['count'] for r in entries),
    'public_checker_raw_differing_formulas': raw_different_count,
    'all_mathematical_bodies_equal_after_only_documented_text_translations_and_whitespace_normalization': True,
    'checker_modified': False,
    'entries': entries,
}
(QA / 'all_math_text_translations.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k != 'entries'}, ensure_ascii=False))

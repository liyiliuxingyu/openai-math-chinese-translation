#!/usr/bin/env python3
"""Check all bilingual title fields and the actual case-sensitive BibTeX output."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess

ROOT = Path(__file__).resolve().parents[1]
QA = ROOT / 'qa/0016'
TARGET = ROOT / 'translated/0016'
SOURCE = QA / 'source_parts'
CN = re.compile(r'〔中文题名：(.*?)〕', re.S)
MATH = re.compile(r'(?<!\\)\$(.*?)(?<!\\)\$|(?<!\\)\\\((.*?)(?<!\\)\\\)', re.S)

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def compact(s): return re.sub(r'\s+', '', s)
def maths(s): return [compact(a if a else b) for a, b in MATH.findall(s)]
def write(p, data): p.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')

def braced(s, start):
    assert s[start] == '{'
    depth = 0
    for i in range(start, len(s)):
        if i and s[i-1] == '\\': continue
        if s[i] == '{': depth += 1
        elif s[i] == '}':
            depth -= 1
            if depth == 0: return s[start+1:i]
    raise ValueError('Unbalanced BibTeX field')

def bib_fields(path):
    s = path.read_text()
    starts = list(re.finditer(r'(?m)^@\w+\s*\{\s*([^,\s]+)\s*,', s))
    result = {}
    for i, m in enumerate(starts):
        chunk = s[m.end():starts[i+1].start() if i+1 < len(starts) else len(s)]
        fields = {}
        for f in re.finditer(r'(?<![A-Za-z0-9_])(title|booktitle)\s*=\s*', chunk):
            fields[f.group(1)] = braced(chunk, f.end())
        result[m.group(1)] = fields
    return result

def bbl_entries(path):
    s = path.read_text()
    matches = list(re.finditer(r'\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}', s))
    result = {}
    for i, m in enumerate(matches):
        end = matches[i+1].start() if i+1 < len(matches) else s.index(r'\end{thebibliography}', m.end())
        assert m.group(1) not in result
        result[m.group(1)] = s[m.end():end]
    return result

baseline = QA / 'bibliography_order_original'
baseline.mkdir(exist_ok=True)
(baseline/'references').mkdir(exist_ok=True)
shutil.copyfile(SOURCE / 'references/references.bib', baseline / 'references/references.bib')
aux = (TARGET / 'main.aux').read_text()
commands = re.findall(r'\\(?:citation|bibstyle|bibdata)\{[^}]*\}', aux)
(baseline / 'original.aux').write_text('\\relax\n' + '\n'.join(commands) + '\n')
env = os.environ.copy()
env.update(json.loads((ROOT / 'deps/latex_env.json').read_text()))
run = subprocess.run(['bibtex', 'original'], cwd=baseline, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
(baseline / 'build.txt').write_text(run.stdout)
assert run.returncode == 0, run.stdout
source, target = bib_fields(SOURCE / 'references/references.bib'), bib_fields(TARGET / 'references/references.bib')
original, rendered = bbl_entries(baseline / 'original.bbl'), bbl_entries(TARGET / 'main.bbl')
assert len(source) == len(target) == 8 and list(source) == list(target)
assert list(original) == list(rendered)
warnings = lambda p: re.findall(r'^Warning--.*', p.read_text(), re.M)
original_warnings, translated_warnings = warnings(baseline / 'original.blg'), warnings(TARGET / 'main.blg')
assert original_warnings == translated_warnings
database_rows, rendered_rows = [], []
for key, fields in source.items():
    for field, value in fields.items():
        translated = target[key][field]
        additions = CN.findall(translated)
        assert len(additions) == 1, (key, field)
        prefix = translated.split('〔中文题名：', 1)[0]
        if key == 'Razborov08' and field == 'title':
            assert prefix.endswith(r'\newline{}{')
            prefix = prefix[:-len(r'\newline{}{')] + '{'
        assert compact(prefix).replace('{','').replace('}','') == compact(value).replace('{','').replace('}',''), (key, field)
        assert Counter(maths(value)) == Counter(maths(prefix)) == Counter(maths(additions[0])), (key, field)
        database_rows.append({'key': key, 'field': field, 'original': value, 'chinese': additions[0], 'original_text_and_math_retained': True, 'chinese_title_math_preserved': True})
for i, (key, entry) in enumerate(rendered.items(), 1):
    rows = [r for r in database_rows if r['key'] == key]
    actual = CN.findall(entry)
    assert len(actual) == len(rows), key
    for row, text in zip(rows, actual):
        assert compact(text) == compact(row['chinese']), (key, row['field'], text)
        assert maths(text) == maths(row['chinese'])
    assert Counter(maths(CN.sub('', entry))) == Counter(maths(original[key])), key
    rendered_rows.append({'number': i, 'key': key, 'result': 'pass', 'all_title_fields_case_sensitive_match': True, 'original_rendered_math_preserved': True, 'title_fields': rows})
assert len(database_rows) == 10
write(QA / 'bibliography_order_check.json', {'original_citation_order_preserved': True, 'cited_entries': len(rendered), 'keys': list(rendered), 'source_warnings_unchanged': translated_warnings})
report = {'result': 'pass', 'sequence': 16, 'checked_utc': datetime.now(timezone.utc).isoformat(), 'database_entries': 8, 'title_fields_checked': 8, 'booktitle_fields_checked': 2, 'rendered_entries_audited': len(rendered), 'all_rendered_entries_covered': True, 'entry_keys_and_order_match_original': True, 'all_title_and_booktitle_math_preserved': True, 'source_bib_sha256': sha(SOURCE / 'references/references.bib'), 'translated_bib_sha256': sha(TARGET / 'references/references.bib'), 'bbl_sha256': sha(TARGET / 'main.bbl'), 'pdf_sha256': sha(TARGET / 'main.pdf'), 'original_bbl_sha256': sha(baseline / 'original.bbl'), 'source_warnings_unchanged': translated_warnings, 'uncited_database_keys': sorted(set(source) - set(rendered)), 'entries': rendered_rows, 'unresolved_issues': [], 'scope': 'Transcription, translation and rendered case preservation, not independent bibliographic fact-checking or proof validation.'}
write(QA / 'rendered_bibliography_math_audit.json', report)
print(json.dumps({k:report[k] for k in ['result','database_entries','title_fields_checked','booktitle_fields_checked','rendered_entries_audited','source_warnings_unchanged']}, ensure_ascii=False))

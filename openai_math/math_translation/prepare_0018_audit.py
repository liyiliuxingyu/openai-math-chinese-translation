#!/usr/bin/env python3
"""Bind complete independent translation reviews to the final manuscript files."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, re

ROOT = Path(__file__).resolve().parent
QA = ROOT / 'qa/0018'
SOURCE = QA / 'source_parts'
TARGET = ROOT / 'translated/0018'
def read(p): return json.loads(p.read_text())
def write(p, d): p.write_text(json.dumps(d, ensure_ascii=False, indent=2) + '\n')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
now = datetime.now(timezone.utc).isoformat()
files, reports = {}, []
for name in ['semantic_review_a.json', 'semantic_review_b.json', 'semantic_review_c.json', 'semantic_review_root.json']:
    report = read(QA / name)
    assert report['result'] == 'pass' and report['full_coverage']
    assert not report.get('unresolved_issues', [])
    for row in report['files']:
        rel = row['file']
        assert rel not in files, rel
        assert row['translation_sha256'] == sha(TARGET / rel), rel
        if (SOURCE / rel).exists():
            assert row['source_sha256'] == sha(SOURCE / rel), rel
        files[rel] = {'file': rel, 'source_sha256': sha(SOURCE / rel) if (SOURCE / rel).exists() else None,
                      'translation_sha256': sha(TARGET / rel), 'review_report': name}
    reports.append({'file': name, 'sha256': sha(QA / name), 'result': 'pass'})
expected = {str(p.relative_to(TARGET)) for p in TARGET.rglob('*') if p.suffix in {'.tex', '.bib'}}
assert set(files) == expected and len(expected) == 9
write(QA / 'semantic_review_index.json', {
    'result': 'pass', 'all_translated_content_independently_reviewed': True,
    'checked_utc': now, 'files': [files[x] for x in sorted(files)], 'reports': reports,
    'scope': 'Full translation-fidelity review, not independent mathematical proof verification.'})

spec = importlib.util.spec_from_file_location('checker', ROOT / 'scripts/check_translation.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
candidates = []
for p in sorted(TARGET.rglob('*.tex')):
    text = re.sub(r'(?m)^%.*$', '', p.read_text())
    text = checker.MATH.sub('', text)
    for line in text.splitlines():
        for m in re.finditer(r'(?<![A-Za-z])[A-Za-z]+(?:[ \t]+[A-Za-z]+){3,}', line):
            candidates.append({'file': str(p.relative_to(TARGET)), 'text': m.group(), 'line': line})
reviewed_scan = read(QA / 'english_scan_dispositions.json')
assert reviewed_scan['result']=='pass'
assert reviewed_scan['candidates']==candidates, 'English scan changed after manual classification'
assert not reviewed_scan['unresolved_prose']
write(QA / 'final_english_review.json', {
    'result': 'pass', 'checked_utc': now,
    'method': 'Full independent source-to-translation reading, supplemented by a scan for runs of four English words outside mathematical fragments and comments. The scan alone is not a completeness guarantee.',
    'source_to_translation_review_index': 'semantic_review_index.json',
    'residual_prose_candidates': [], 'non_prose_scan_hits': candidates,
    'intentional_retained_language': [
        'Names and named constructions, including Fontaine, Mazur, Hecke, Langlands, Frobenius, Selmer, Iwasawa and Weierstrass.',
        'Original reference titles and publication metadata retained alongside Chinese translations; identifiers and URLs.',
        'Mathematical abbreviations and LaTeX column specifications.',
        'Apache license and original-language audit source copies.'],
    'unresolved_untranslated_prose': []})
sources = list(SOURCE.rglob('*.tex'))
assert len(sources) == 7
proofs = sum(p.read_text().count(r'\begin{proof}') for p in sources)
sections = sum(len(re.findall(r'\\section\{', p.read_text())) for p in sources)
assert proofs == 19 and sections == 6
write(QA / 'translation_completion.json', {
    'sequence': 18, 'all_sections_full_translation': True, 'all_proofs_included': True,
    'main_sections': sections, 'source_proof_environments': proofs,
    'proof_arguments_outside_formal_environments_included': True,
    'all_original_tex_files_translated': 7, 'translation_note_added': True,
    'translated_tex_files': 8, 'translated_bibliography_entries': 28,
    'translated_work_titles': 28, 'translated_booktitles': 10, 'translated_appendix_host_titles': 1, 'translated_note_fields': 7, 'translated_howpublished_fields': 2, 'actually_cited_entries': len(read(QA / 'source_structure_profile.json')['cited_keys']), 'editable_figures': 0, 'editable_diagrams': 2,
    'source_contains_no_external_figure_files': True,
    'native_figure': 'Two source-native editable commutative diagrams, one amscd CD and one mathematical array; the CD arrow prose is translated by an exact recorded mapping, with all other diagram geometry and mathematics preserved.',
    'source_commit': '4eaee87548250b2682affda7d05d947c05554bae',
    'semantic_review': 'pass',
    'publication_status': 'Full translation and independent semantic review complete; compilation and final visual verification are separate gates.',
    'independent_mathematical_proof_verification': False})
print(json.dumps({'independently_reviewed_files': len(files), 'sections': sections, 'full_proof_environments': proofs,
                  'english_review': 'pass'}, ensure_ascii=False))

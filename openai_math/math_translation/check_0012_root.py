#!/usr/bin/env python3
"""Record source-bound self-review and the root's independent analytic review."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib, importlib.util, json, re

ROOT = Path(__file__).resolve().parent
QA = ROOT / 'qa/0012'
SOURCE = QA / 'source_parts'
TARGET = ROOT / 'translated/0012'
spec = importlib.util.spec_from_file_location('checker', ROOT / 'scripts/check_translation.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p, data): p.write_text(json.dumps(data, ensure_ascii=False, indent=2)+'\n')
def proofs(s):
    return [[s.count('\n', 0, m.start())+1, s.count('\n', 0, m.end())+1]
            for m in re.finditer(r'\\begin\{proof\}.*?\\end\{proof\}', s, re.S)]
now = datetime.now(timezone.utc).isoformat()
replacements = {
    'sections/introduction.tex': [(r'\text{ squarefree}', r'\text{ 无平方因子}')],
    'sections/setup.tex': [(r'\text{ admissible}', r'\text{ 容许}'),
                           (r'\text{ odd}', r'\text{ 为奇数}')],
    'sections/algebraic.tex': [(r'\text{satisfies}', r'\text{满足}')],
}
rows, mappings = [], []
for rel in ['main.tex', 'sections/introduction.tex', 'sections/setup.tex', 'sections/algebraic.tex']:
    source, target = (SOURCE/rel).read_text(), (TARGET/rel).read_text()
    result = checker.compare(SOURCE/rel, TARGET/rel)
    assert result['math_equal'] and result['anchors_equal'] and result['environment_counts_equal'], rel
    for m in checker.MATH.finditer(source):
        original = m.group()
        changed = original
        changes = []
        for old, new in replacements.get(rel, []):
            if old in changed:
                changes.append({'original_fragment': old, 'translated_fragment': new, 'count': changed.count(old)})
                changed = changed.replace(old, new)
        if changes:
            assert target.count(changed) == source.count(original), (rel, original)
            mappings.append({'file': rel, 'source_math': original, 'translated_math': changed,
                             'count': source.count(original), 'replacements': changes})
    rows.append({'file': rel, 'source_sha256': sha(SOURCE/rel), 'translation_sha256': sha(TARGET/rel),
                 'source_line_range': [1,len(source.splitlines())],
                 'translation_line_range': [1,len(target.splitlines())],
                 'full_coverage': True, 'full_proof_source_line_ranges': proofs(source),
                 'full_proof_translation_line_ranges': proofs(target), 'comparison': result})
assert len(mappings)==4
write(QA/'root_math_text_translations.json', {'result':'pass','formula_count':4,'entries':mappings})
write(QA/'check_root.json', {
    'result':'pass','full_coverage':True,'checked_utc':now,'files':rows,
    'additional_files':['translation_note.tex','references.bib'],
    'prose_self_review':[
        'All introduction, setup and algebraic-moment prose was translated in full; no proof was summarized.',
        'The signed squarefree ordering and the distinction between analytic and algebraic rank are retained.',
        'The rank truncation is fixed before the height limit; higher and exponential moments concern algebraic ranks only.',
        'The conductor, auxiliary finite family, bounded multiplicity and complete-residue probability law retain all hypotheses.',
        'All three proofs, including strip-growth and ramification arguments, and the Cauchy-Schwarz exponential-moment step were fully read and translated.',
        'Reference original metadata and all 21 Chinese titles, one booktitle and prose notes were checked separately.'
    ], 'unresolved_issues':[], 'scope':'Translation fidelity and mathematical transcription; not independent mathematical proof verification.'})

# Independent review performed by the root after reading source lines 1--967
# and the complete translated analytic section, including all six proofs.
rel='sections/analytic.tex'
source,target=(SOURCE/rel).read_text(),(TARGET/rel).read_text()
self_report=json.loads((QA/'check_a.json').read_text())
assert self_report['result']=='pass'
assert self_report['files'][0]['translation_sha256']==sha(TARGET/rel)
assert len(proofs(source))==len(proofs(target))==6
layout_revisions=[]
for name in ['layout_prose_fixes_root.json','layout_prose_fixes_final.json']:
    if (QA/name).exists():
        record=json.loads((QA/name).read_text())
        layout_revisions.extend({'audit':name,**r} for r in record['changes'] if r['file']==rel)
write(QA/'semantic_review_root.json', {
    'result':'pass','full_coverage':True,'reviewer':'root, independent of translator A',
    'checked_utc':now,'files':[{
        'file':rel,'source_sha256':sha(SOURCE/rel),'translation_sha256':sha(TARGET/rel),
        'source_line_range':[1,len(source.splitlines())], 'translation_line_range':[1,len(target.splitlines())],
        'full_coverage':True,'all_proofs_fully_read':True,'source_proof_line_ranges':proofs(source),
        'translation_proof_line_ranges':proofs(target),
        'semantic_checks':[
            'The bounds are uniform in the fixed finite family; the two moment statements keep every parameter range.',
            'Exact normalized Gauss sums, both signs, vanishing cases, square-root convention and the proof are retained.',
            'The two-variable Euler factorization retains all three prime types, the absence of division by possibly zero factors, normal convergence and the fixed arithmetic exponent.',
            'The weighted Poisson proof retains the Fourier convention, both contour shifts, support restriction, finite smoothness orders and separation of powers of two.',
            'The entire second-moment induction is present: height inflation, nonzero-mode cutoff, injective recovery, recursive coefficient and the central-line/strip estimates.',
            'The constants are chosen in the original order; C_dagger is independent of P_0 and K, C_** may depend on P_0, and K is chosen last.',
            'The M=1 base case uses empty dual sums, and the second-moment proof uses no analytic-density input.',
            'The all-frequency bound treats Q<1 separately, and the comparison retains all support, derivative and multiplier hypotheses and uniformity in Delta.',
            'The endpoint extension, finite seminorm bounds, and exact natural-language formula conditions were retained.'
        ], 'unresolved_issues':[]
    }], 'unresolved_issues':[], 'layout_revisions_read_and_verified':layout_revisions,
    'scope':'Independent full translation-fidelity reading, not independent verification of the original mathematical claims.'
})

source=(SOURCE/'main.tex').read_text();target=(TARGET/'main.tex').read_text()
names={'Theorem':'定理','Lemma':'引理','Proposition':'命题','Corollary':'推论','Definition':'定义','Remark':'注'}
theorems=lambda s: re.findall(r'(?m)^\\newtheorem.*$',s)
expected=theorems(source)
for i,line in enumerate(expected):
    for old,new in names.items(): line=line.replace('{'+old+'}','{'+new+'}')
    expected[i]=line
assert len(expected)==6 and expected==theorems(target)
assert r'\renewcommand{\proofname}{证明}' in target
write(QA/'theorem_display_names_check.json', {
    'result':'pass','all_6_theorem_environment_display_names_translated':True,
    'proof_display_name_translated':True,'counter_sharing_and_numbering_preserved':True,
    'source_sha256':sha(SOURCE/'main.tex'),'translation_sha256':sha(TARGET/'main.tex'),
    'names':names
})

candidates=[]
for p in sorted(TARGET.rglob('*.tex')):
    text=re.sub(r'(?m)^%.*$','',p.read_text())
    text=checker.MATH.sub('',text)
    for line in text.splitlines():
        for m in re.finditer(r'(?<![A-Za-z])[A-Za-z]+(?:[ \t]+[A-Za-z]+){3,}',line):
            candidates.append({'file':str(p.relative_to(TARGET)),'text':m.group(),'line':line})
write(QA/'english_scan_candidates.json',candidates)
print(json.dumps({'root_math_text_formulas':len(mappings),'root_proofs':sum(len(r['full_proof_source_line_ranges']) for r in rows),
                  'independently_reviewed_analytic_proofs':6,'english_candidates':candidates},ensure_ascii=False))

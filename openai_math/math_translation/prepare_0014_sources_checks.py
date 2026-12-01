#!/usr/bin/env python3
"""Prepare immutable source comparison copies and the root's exact text mappings."""
from pathlib import Path
from collections import Counter
import hashlib,importlib.util,json,re,shutil
ROOT=Path(__file__).resolve().parent;QA=ROOT/'qa/0014';SRC=ROOT/'original/0014/build';DST=ROOT/'translated/0014'
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
spec=importlib.util.spec_from_file_location('checker',ROOT/'scripts/check_translation.py');checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
source_files=sorted(SRC.rglob('*.tex'));assert len(source_files)==13
shutil.copytree(SRC,QA/'source_parts',dirs_exist_ok=True)
combined='\n'.join(p.read_text() for p in source_files)
keys=re.findall(r'\\bibitem\{([^}]+)\}',(SRC/'references.tex').read_text())
cited=set()
for k in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}',combined):cited.update(k.split(','))
profile={'source_tex_files':len(source_files),'source_sections':len(re.findall(r'\\section\{',combined)),
 'source_subsections':len(re.findall(r'\\subsection\{',combined)),
 'source_proof_environments':combined.count(r'\begin{proof}'),'source_figures':combined.count(r'\begin{figure}'),
 'source_table_environments':combined.count(r'\begin{table}'),'source_tabular_environments':combined.count(r'\begin{tabular}'),
 'source_labels':len(re.findall(r'\\label\{([^}]+)\}',combined)),
 'source_math_fragments':len(list(checker.MATH.finditer(combined))),
 'body_math_fragments':sum(len(list(checker.MATH.finditer(p.read_text()))) for p in source_files if p.name!='references.tex'),
 'reference_math_fragments':len(list(checker.MATH.finditer((SRC/'references.tex').read_text()))),
 'bibliography_keys':keys,'cited_keys':sorted(cited),'all_bibliography_entries_cited':set(keys)==cited}
assert profile['source_sections']==8 and profile['source_proof_environments']==25 and len(keys)==17
write(QA/'source_structure_profile.json',profile)
entries=[]
per_file={
 'sections/01-introduction.tex':[(r'\text{ distinct}',r'\text{ 两两不同}')],
 'sections/08-induction.tex':[(r'\text{independent elements of }',r'\text{个独立元素属于 }'),(r'\text{ odd}',r'\text{ 为奇数}'),(r'\text{ even}',r'\text{ 为偶数}')],
}
for rel,replacements in per_file.items():
    source=(SRC/rel).read_text();target=(DST/rel).read_text()
    for m in checker.MATH.finditer(source):
        old=m.group();new=old;subs=[]
        for a,b in replacements:
            n=new.count(a)
            if n:new=new.replace(a,b);subs.append({'original_fragment':a,'translated_fragment':b,'count':n})
        if old!=new:
            assert target.count(new)==source.count(old)
            entries.append({'file':rel,'source_math':old,'translated_math':new,'count':source.count(old),'replacements':subs})
write(QA/'root_math_text_translations.json',{'entries':entries,'scope':'Natural-language text within complete formulas only.'})
files=['paper.tex','preamble.tex','references.tex','figures/deletion-block.tex','figures/reassociation.tex','sections/01-introduction.tex','sections/08-induction.tex']
def proofs(s):
    return [[s[:m.start()].count('\n')+1,s[:m.end()].count('\n')+1] for m in re.finditer(r'\\begin\{proof\}.*?\\end\{proof\}',s,re.S)]
rows=[]
for rel in files:
    a=SRC/rel;b=DST/rel;s=a.read_text();t=b.read_text()
    result=checker.compare(a,b)
    assert result['anchors_equal'] and result['environment_counts_equal'],rel
    rows.append({'file':rel,'source_sha256':sha(a),'translation_sha256':sha(b),'source_line_range':[1,len(s.splitlines())],
      'translation_line_range':[1,len(t.splitlines())],'full_coverage':True,
      'full_proof_source_line_ranges':proofs(s),'full_proof_translation_line_ranges':proofs(t),'comparison':result})
write(QA/'check_root.json',{'result':'pass','full_coverage':True,'files':rows,'additional_files':['translation_note.tex'],
 'prose_self_review':['Source introduction and final induction section read fully and translated sentence by sentence.',
 'All three formal proofs and the entire generator-selection argument outside proof environments retained.',
 'Ordinary y-depth distinguished from B-count; no assumption that all characteristic-two solutions lift.',
 'Hall-word independence, integral saturation, per-length dimension equality and continuous weight completion retained.',
 'All 17 original reference titles and one book title retained, with Chinese annotations and exact reversible metadata changes.',
 'Both editable figures retain all original mathematical labels and geometric code; all captions and prose nodes translated.'],
 'unresolved_issues':[],'scope':'Translation fidelity and transcription, not independent mathematical proof verification.'})
print(json.dumps(profile,ensure_ascii=False,indent=2))

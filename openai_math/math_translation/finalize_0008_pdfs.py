#!/usr/bin/env python3
"""Audit manuscript 008 and create its standalone and linked cumulative PDFs."""
from collections import Counter
from datetime import datetime,timezone
from pathlib import Path
import hashlib,importlib.util,json,re,shutil
import fitz
ROOT=Path(__file__).resolve().parent;OUT=ROOT.parent/'output'
QA=ROOT/'qa/0008';SOURCE=QA/'source_parts';TARGET=ROOT/'translated/0008'
spec=importlib.util.spec_from_file_location('checker',ROOT/'scripts/check_translation.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def maths(s):return Counter(checker.canonical_math(checker.body(m)) for m in checker.MATH.finditer(s))

mapping=read(QA/'source_mapping.json')
original=ROOT/'originals'/mapping['source_dir']/'build'
for row in mapping['files']:
    assert digest(original/row['file'])==row['original_sha256']
    assert (SOURCE/row['file']).read_bytes()==(original/row['file']).read_bytes()
assert len(mapping['files'])==10
results={str(p.relative_to(SOURCE)):checker.compare(p,TARGET/p.relative_to(SOURCE)) for p in sorted(SOURCE.rglob('*.tex'))}
assert len(results)==9
write(QA/'full_structure_check.json',{'method':checker.__doc__,'source':str(SOURCE),'translation':str(TARGET),'all_equal':all(r['math_equal'] and r['anchors_equal'] and r['environment_counts_equal'] for r in results.values()),'files':results})
assert all(r['anchors_equal'] and r['environment_counts_equal'] for r in results.values())
assert all(r['math_equal'] for r in results.values()),{k:r['math_differences'] for k,r in results.items() if not r['math_equal']}
for rel in results:
    src=(SOURCE/rel).read_text();dst=(TARGET/rel).read_text()
    for pattern in [r'\\hyperref\[([^\]]+)\]',r'\\(?:ref|pageref)\*\{([^}]+)\}']:
        assert Counter(re.findall(pattern,src))==Counter(re.findall(pattern,dst)),rel
# Bibliographic titles retain the original and add a Chinese title. Additional
# mathematics must be exactly the fragments in the documented Chinese fields.
bib_audit=read(QA/'reference_translation_audit.json')
src_bib=(SOURCE/'references/references.bib').read_text()
dst_bib=(TARGET/'references/references.bib').read_text()
expected=Counter()
for row in bib_audit['field_changes']:
    if row['field'] in ['title','booktitle']:expected+=maths(row['chinese'])
assert not(maths(src_bib)-maths(dst_bib))
assert maths(dst_bib)-maths(src_bib)==expected
entry_keys=lambda s:re.findall(r'(?m)^@\w+\{([^,]+),',s)
assert entry_keys(src_bib)==entry_keys(dst_bib) and len(entry_keys(src_bib))==86
assert Counter(checker.ANCHOR.findall(src_bib))==Counter(checker.ANCHOR.findall(dst_bib))
assert ['https://github.com/openai/math']+re.findall(r'https?://[^\s{}]+',src_bib)==re.findall(r'https?://[^\s{}]+',dst_bib)
assert bib_audit['translated_sha256']==digest(TARGET/'references/references.bib')
write(QA/'bibliography_math_check.json',{'entries':86,'all_original_keys_and_urls_preserved':True,'original_math_fragments':sum(maths(src_bib).values()),'translated_math_fragments':sum(maths(dst_bib).values()),'original_math_fragments_removed':0,'expected_bilingual_math_duplicates':dict(expected),'all_changes_explained_by_bilingual_titles':True})
# Node geometry and edge paths remain exactly as in the source diagram.
figure=(SOURCE/'figures/reduction-overview.tex').read_text()
figure_zh=(TARGET/'figures/reduction-overview.tex').read_text()
for pattern in [r'\\node\[(.*?)\]\s*\(([^)]+)\)',r'\\draw\[line\]\s*\(([^;]+);',r'\\begin\{tikzpicture\}\[(.*?)\]\s*\\node']:
    left=re.findall(pattern,figure,re.S);right=re.findall(pattern,figure_zh,re.S)
    if 'draw' in pattern:
        # Only the short text on one edge is localized; its path and style stay.
        left=[s.replace('{polynomial\\\\evaluation}','{多项式\\\\求值}') for s in left]
    assert left==right,pattern
assert len(list(TARGET.rglob('*.tex')))==10
assert all('% Modified: Chinese translation and typesetting' in p.read_text()[:300] for p in [*TARGET.rglob('*.tex'),*TARGET.rglob('*.bib')])
assert (TARGET/'LICENSE').read_bytes()==(ROOT/'source_catalog/LICENSE').read_bytes()
completion=read(QA/'translation_completion.json')
assert completion['all_sections_full_translation'] and completion['all_proofs_included']
assert read(QA/'final_english_review.json')['result']=='pass'
semantic=read(QA/'semantic_review_index.json')
assert semantic['result']=='pass' and semantic['all_translated_content_independently_reviewed']
for row in semantic['files']:
    assert digest(TARGET/row['file'])==row['translation_sha256'],row['file']
log=(TARGET/'main.log').read_text()
bad=[s for s in log.splitlines() if re.search(r'^!|Overfull|Missing character|LaTeX Warning:|Package .* Warning:',s)]
assert not bad,bad
for i in [1,3,4,5]:assert 'Output written on main.pdf' in (TARGET/f'build_pass_{i}.txt').read_text()
original_bib_warnings=re.findall(r'^Warning--.*', (QA/'bibliography_order_original/original.blg').read_text(),re.M)
translated_bib_warnings=re.findall(r'^Warning--.*', (TARGET/'main.blg').read_text(),re.M)
assert translated_bib_warnings==original_bib_warnings==["Warning--there's a number but no volume in Mazur1995"]
assert 'error message' not in (TARGET/'main.blg').read_text()
assert read(QA/'bibliography_order_check.json')['original_citation_order_preserved']

standalone=OUT/'008_有理数域上的Hilbert第十问题_中文全译.pdf'
shutil.copyfile(TARGET/'main.pdf',standalone)
manifest=read(ROOT/'publication_manifest.json');prior=[p for p in manifest['papers'] if p['sequence']<=7]
assert len(prior)==7 and sum(p['pages'] for p in prior)==573
assert all(digest(Path(p['path']))==p['sha256'] for p in prior)
sources=[Path(p['path']) for p in prior]+[standalone]
labels=[p['title_zh'] for p in prior]+['有理数域上的 Hilbert 第十问题']
merged=fitz.open();toc=[];offset=0;expected_internal=expected_external=0
for index,(source_path,label) in enumerate(zip(sources,labels),1):
    with fitz.open(source_path) as source:
        merged.insert_pdf(source,links=False)
        toc.append([1,f'第 {index:03d} 篇　{label}',offset+1])
        toc.extend([[level+1,title,page+offset] for level,title,page in source.get_toc()])
        for local_index,page in enumerate(source):
            assert '\ufffd' not in page.get_text()
            assert abs(page.rect.width-595.276)<1 and abs(page.rect.height-841.89)<1
            for link in page.get_links():
                if link['kind']==fitz.LINK_URI:
                    new_link={'kind':fitz.LINK_URI,'from':link['from'],'uri':link['uri']};expected_external+=1
                elif link['kind'] in (fitz.LINK_GOTO,fitz.LINK_NAMED) and link.get('page',-1)>=0:
                    dest=link['page'];assert 0<=dest<len(source)
                    point=link['to']
                    if link['kind']==fitz.LINK_NAMED:point=point*source[dest].transformation_matrix
                    assert -1<=point.x<=source[dest].rect.width+1 and -1<=point.y<=source[dest].rect.height+1
                    new_link={'kind':fitz.LINK_GOTO,'from':link['from'],'page':dest+offset,'to':point};expected_internal+=1
                else:raise AssertionError(f'Unrecognized PDF link: {link}')
                merged[offset+local_index].insert_link(new_link)
        offset+=len(source)
merged.set_toc(toc)
merged.set_metadata({'title':'OpenAI math 中文全译：第001至008篇','author':'OpenAI','subject':'固定源提交 4eaee87548250b2682affda7d05d947c05554bae；中文全文翻译与排版','creator':'XeLaTeX / PyMuPDF'})
combined=OUT/'OpenAI_math_中文全译_第001至008篇_合订本.pdf'
merged.save(combined,garbage=4,deflate=True);merged.close()
with fitz.open(combined) as omnibus:
    assert len(omnibus)==offset
    counts=Counter(l['kind'] for p in omnibus for l in p.get_links())
    assert counts[fitz.LINK_GOTO]==expected_internal and counts[fitz.LINK_URI]==expected_external
    page_index=0
    for p in sources:
        with fitz.open(p) as d:
            for page in d:
                assert omnibus[page_index].get_text()==page.get_text();page_index+=1
    for p in omnibus:
        for l in p.get_links():
            if l['kind']==fitz.LINK_GOTO:
                dest=l['page'];assert 0<=dest<len(omnibus)
                assert -1<=l['to'].x<=omnibus[dest].rect.width+1 and -1<=l['to'].y<=omnibus[dest].rect.height+1
    combined_record={'path':str(combined),'filename':combined.name,'pages':len(omnibus),'bookmarks':len(omnibus.get_toc()),'internal_links':expected_internal,'external_links':expected_external,'sha256':digest(combined)}
with fitz.open(standalone) as doc:
    counts=Counter(l['kind'] for p in doc for l in p.get_links())
    single_record={'sequence':8,'title_zh':labels[-1],'filename':standalone.name,'path':str(standalone),'pages':len(doc),'sha256':digest(standalone),'internal_links':counts[fitz.LINK_NAMED]+counts[fitz.LINK_GOTO],'external_links':counts[fitz.LINK_URI],'bookmarks':len(doc.get_toc())}
validation={'sequence':8,'checked_utc':datetime.now(timezone.utc).isoformat(),'source_commit':mapping['source_commit'],'source_original_pdf_pages':62,'main_sections':7,'appendices':0,'source_tex_files':9,'translated_tex_files':10,'body_math_fragments':sum(r['source_math_fragments'] for r in results.values()),'all_anchors_and_environment_counts_equal':True,'all_body_mathematics_equal':True,'raw_body_mathematics_multisets_equal':True,'references':{'database_entries':86,'cited_entries':read(QA/'bibliography_order_check.json')['cited_entries'],'titles':86,'original_titles_retained':True,'chinese_titles_added':True,'original_math_fragments_removed':0,'math_fragments_duplicated_in_bilingual_titles':sum(expected.values()),'audit':'reference_translation_audit.json'},'compiled_passes':{'xelatex':4,'bibtex':1},'errors_undefined_references_missing_glyphs_overfull_warnings':bad,'format':'ctexart default font settings; A4; 20 mm margins; 11 pt','combined_page_text_exactly_matches_source_pdfs':True,'combined_link_targets_valid':True,'standalone':single_record,'combined':combined_record,'visual_review':'pending separate complete-page reports','scope_note':'Transcription, translation and layout checks do not independently establish the truth of the original mathematical claims.'}
validation['bibliography_source_data_warnings_unchanged']=translated_bib_warnings
write(QA/'final_validation.json',validation)
write(QA/'prepared_publication_records.json',{'paper':single_record,'combined':combined_record})
print(json.dumps({'paper':single_record,'combined':combined_record,'body_math_fragments':validation['body_math_fragments'],'formula_and_link_checks':'passed'},ensure_ascii=False,indent=2))

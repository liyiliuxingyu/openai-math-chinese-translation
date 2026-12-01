#!/usr/bin/env python3
"""Audit manuscript 011 and create its standalone and linked cumulative PDFs."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib, importlib.util, json, re, shutil
import fitz
ROOT=Path(__file__).resolve().parent; OUT=ROOT.parent/'output'
QA=ROOT/'qa/0011'; SOURCE=QA/'source_parts'; TARGET=ROOT/'translated/0011'
spec=importlib.util.spec_from_file_location('checker',ROOT/'scripts/check_translation.py')
checker=importlib.util.module_from_spec(spec); spec.loader.exec_module(checker)
def read(p): return json.loads(p.read_text())
def write(p,d): p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def maths(s): return Counter(checker.canonical_math(checker.body(m)) for m in checker.MATH.finditer(s))

mapping=read(QA/'source_mapping.json')
original=ROOT/'originals'/mapping['source_dir']/'build'
for row in mapping['files']:
    assert digest(original/row['file'])==row['original_sha256']
    assert (SOURCE/row['file']).read_bytes()==(original/row['file']).read_bytes()
assert len(mapping['files'])==16
results={str(p.relative_to(SOURCE)):checker.compare(p,TARGET/p.relative_to(SOURCE)) for p in sorted(SOURCE.rglob('*.tex'))}
assert len(results)==15
assert all(r['anchors_equal'] and r['environment_counts_equal'] for r in results.values())
raw_differing=[k for k,r in results.items() if not r['math_equal']]
assert raw_differing==['sections/01-nonvanishing.tex','sections/03-heegner.tex'],raw_differing
exceptions=read(QA/'all_math_text_translations.json')
assert exceptions['formula_count']==4 and exceptions['condition_count']==6
for rel in results:
    normalized=(SOURCE/rel).read_text();translated=(TARGET/rel).read_text()
    for row in exceptions['entries']:
        if row['file']!=rel: continue
        assert normalized.count(row['source_math'])==row['count']
        assert translated.count(row['translated_math'])==row['count']
        intended=row['source_math']
        for replacement in row['replacements']:
            assert intended.count(replacement['original_fragment'])==replacement['count']
            intended=intended.replace(replacement['original_fragment'],replacement['translated_fragment'])
        assert intended==row['translated_math']
        normalized=normalized.replace(row['source_math'],row['translated_math'])
    assert maths(normalized)==maths(translated),rel
write(QA/'full_structure_check.json',{'method':checker.__doc__,'source':str(SOURCE),'translation':str(TARGET),'raw_all_equal':False,'all_equal_after_documented_natural_language_only_translations':True,'documented_formula_text_translation_audit':'all_math_text_translations.json','formula_text_translations':{'formulas':4,'condition_words':6},'files':results})
# One original editable picture: preserve every geometric command exactly.
figure_rel='sections/07-prime-graphs.tex'
figure_pattern=r'\\begin\{picture\}.*?\\end\{picture\}'
source_picture=re.findall(figure_pattern,(SOURCE/figure_rel).read_text(),re.S)
target_picture=re.findall(figure_pattern,(TARGET/figure_rel).read_text(),re.S)
assert len(source_picture)==len(target_picture)==1
assert source_picture[0]==target_picture[0].replace('圈','Cycle').replace('路径','Path')
write(QA/'native_figure_check.json',{'result':'pass','native_editable_picture_count':1,'source':figure_rel,'all_geometry_identical_after_reversing_two_label_translations':True,'label_changes':{'Cycle':'圈','Path':'路径'}})

for rel in results:
    src=(SOURCE/rel).read_text(); dst=(TARGET/rel).read_text()
    for pattern in [r'\\hyperref\[([^\]]+)\]',r'\\(?:ref|pageref)\*\{([^}]+)\}']:
        assert Counter(re.findall(pattern,src))==Counter(re.findall(pattern,dst)),rel
bib_audit=read(QA/'reference_translation_audit.json')
src_bib=(SOURCE/'references.bib').read_text(); dst_bib=(TARGET/'references.bib').read_text()
expected=Counter()
for row in bib_audit['field_changes']:
    if row['field'] in ['title','booktitle']: expected+=maths(row['chinese'])
assert not(maths(src_bib)-maths(dst_bib))
assert maths(dst_bib)-maths(src_bib)==expected
entry_keys=lambda s:re.findall(r'(?m)^@\w+\{([^,]+),',s)
assert entry_keys(src_bib)==entry_keys(dst_bib) and len(entry_keys(src_bib))==96
assert Counter(checker.ANCHOR.findall(src_bib))==Counter(checker.ANCHOR.findall(dst_bib))
assert ['https://github.com/openai/math']+re.findall(r'https?://[^\s{}]+',src_bib)==re.findall(r'https?://[^\s{}]+',dst_bib)
assert bib_audit['translated_sha256']==digest(TARGET/'references.bib')
write(QA/'bibliography_math_check.json',{'entries':96,'all_original_keys_and_urls_preserved':True,'original_math_fragments':sum(maths(src_bib).values()),'translated_math_fragments':sum(maths(dst_bib).values()),'original_math_fragments_removed':0,'expected_bilingual_math_duplicates':dict(expected),'all_changes_explained_by_bilingual_titles':True})
assert len(list(TARGET.rglob('*.tex')))==16
assert all('% Modified: Chinese translation and typesetting' in p.read_text()[:300] for p in [*TARGET.rglob('*.tex'),*TARGET.rglob('*.bib')])
assert (TARGET/'LICENSE').read_bytes()==(ROOT/'source_catalog/LICENSE').read_bytes()
theorem_names=read(QA/'theorem_display_names_check.json')
assert theorem_names['result']=='pass'
assert theorem_names['all_12_theorem_environment_display_names_translated']
assert theorem_names['proof_display_name_translated'] and theorem_names['counter_sharing_and_numbering_preserved']
assert theorem_names['translation_sha256']==digest(TARGET/'main.tex')
completion=read(QA/'translation_completion.json')
assert completion['all_sections_full_translation'] and completion['all_proofs_included']
assert read(QA/'final_english_review.json')['result']=='pass'
semantic=read(QA/'semantic_review_index.json')
assert semantic['result']=='pass' and semantic['all_translated_content_independently_reviewed']
for row in semantic['files']:
    assert digest(TARGET/row['file'])==row['translation_sha256'],row['file']
for row in semantic['reports']:
    assert digest(QA/row['file'])==row['sha256'],row['file']
log=(TARGET/'main.log').read_text()
bad=[s for s in log.splitlines() if re.search(r'^!|Overfull|Missing character|LaTeX Warning:|Package .* Warning:',s)]
assert not bad,bad
for i in [1,3,4,5]: assert 'Output written on main.pdf' in (TARGET/f'build_pass_{i}.txt').read_text()
original_bib_warnings=re.findall(r'^Warning--.*',(QA/'bibliography_order_original/original.blg').read_text(),re.M)
translated_bib_warnings=re.findall(r'^Warning--.*',(TARGET/'main.blg').read_text(),re.M)
assert translated_bib_warnings==original_bib_warnings
assert 'error message' not in (TARGET/'main.blg').read_text()
assert read(QA/'bibliography_order_check.json')['original_citation_order_preserved']
rendered=read(QA/'rendered_bibliography_math_audit.json')
assert rendered['result']=='pass' and rendered['all_rendered_entries_covered']
assert rendered['bbl_sha256']==digest(TARGET/'main.bbl')
assert rendered['pdf_sha256']==digest(TARGET/'main.pdf')

standalone=OUT/'011_Goldfeld的解析密度猜想与椭圆曲线的2-逆命题_中文全译.pdf'
shutil.copyfile(TARGET/'main.pdf',standalone)
manifest=read(ROOT/'publication_manifest.json');prior=[p for p in manifest['papers'] if p['sequence']<=10]
assert len(prior)==10 and sum(p['pages'] for p in prior)==758
assert all(digest(Path(p['path']))==p['sha256'] for p in prior)
sources=[Path(p['path']) for p in prior]+[standalone]
labels=[p['title_zh'] for p in prior]+['Goldfeld 的解析密度猜想与椭圆曲线的 2-逆命题']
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
merged.set_metadata({'title':'OpenAI math 中文全译：第001至011篇','author':'OpenAI','subject':'固定源提交 4eaee87548250b2682affda7d05d947c05554bae；中文全文翻译与排版','creator':'XeLaTeX / PyMuPDF'})
combined=OUT/'OpenAI_math_中文全译_第001至011篇_合订本.pdf'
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
    single_record={'sequence':11,'title_zh':labels[-1],'filename':standalone.name,'path':str(standalone),'pages':len(doc),'sha256':digest(standalone),'internal_links':counts[fitz.LINK_NAMED]+counts[fitz.LINK_GOTO],'external_links':counts[fitz.LINK_URI],'bookmarks':len(doc.get_toc())}
validation={'sequence':11,'checked_utc':datetime.now(timezone.utc).isoformat(),'source_commit':mapping['source_commit'],'source_original_pdf_pages':130,'main_sections':14,'appendices':0,'source_tex_files':15,'translated_tex_files':16,'body_math_fragments':sum(r['source_math_fragments'] for r in results.values()),'all_anchors_and_environment_counts_equal':True,'all_body_mathematics_equal_after_documented_text_translation':True,'raw_body_mathematics_multisets_equal':False,'documented_natural_language_formula_changes':{'formulas':4,'condition_words':6,'audit':'all_math_text_translations.json'},'references':{'database_entries':96,'cited_entries':read(QA/'bibliography_order_check.json')['cited_entries'],'titles':96,'booktitles':6,'original_titles_retained':True,'chinese_titles_added':True,'original_math_fragments_removed':0,'math_fragments_duplicated_in_bilingual_titles':sum(expected.values()),'audit':'reference_translation_audit.json'},'compiled_passes':{'xelatex':4,'bibtex':1},'errors_undefined_references_missing_glyphs_overfull_warnings':bad,'format':'ctexart default font settings; A4; 20 mm margins; 11 pt','combined_page_text_exactly_matches_source_pdfs':True,'combined_link_targets_valid':True,'standalone':single_record,'combined':combined_record,'visual_review':'pending separate complete-page reports','scope_note':'Transcription, translation and layout checks do not independently establish the truth of the original mathematical claims.'}
validation['bibliography_source_data_warnings_unchanged']=translated_bib_warnings
write(QA/'final_validation.json',validation)
write(QA/'prepared_publication_records.json',{'paper':single_record,'combined':combined_record})
print(json.dumps({'paper':single_record,'combined':combined_record,'body_math_fragments':validation['body_math_fragments'],'formula_and_link_checks':'passed'},ensure_ascii=False,indent=2))

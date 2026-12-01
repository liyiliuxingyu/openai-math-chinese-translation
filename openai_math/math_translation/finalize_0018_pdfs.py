#!/usr/bin/env python3
"""Validate manuscript 018 and create linked standalone/cumulative PDFs."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib, importlib.util, json, re, shutil
import fitz

ROOT=Path(__file__).resolve().parent
QA=ROOT/'qa/0018';SRC=QA/'source_parts';DST=ROOT/'translated/0018';OUT=ROOT.parent/'output'
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
spec=importlib.util.spec_from_file_location('checker',ROOT/'scripts/check_translation.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
def maths(s):return Counter(re.sub(r'\s+','',checker.body(m)) for m in checker.MATH.finditer(s))

profile=read(QA/'source_structure_profile.json');mapping=read(QA/'source_mapping.json')
assert sha(ROOT/'scripts/check_translation.py')==profile['checker_sha256']
assert mapping['sequence']==18 and mapping['source_commit']=='4eaee87548250b2682affda7d05d947c05554bae'
assert len(mapping['source_files'])==10
for row in mapping['source_files']:
    rel=row['path'][len(mapping['source_dir'])+1:];data=(ROOT/'original/0018'/rel).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['sha']
    if rel.startswith('build/source/'):assert data==(SRC/rel[len('build/source/'):]).read_bytes()
results={str(p.relative_to(SRC)):checker.compare(p,DST/p.relative_to(SRC)) for p in sorted(SRC.rglob('*.tex'))}
assert len(results)==7 and sum(r['source_math_fragments'] for r in results.values())==1138
assert profile['sections']==6 and profile['subsections']==15 and profile['proofs']==19
assert all(r['anchors_equal'] and r['environment_counts_equal'] for r in results.values())
formula=read(QA/'all_math_text_translations.json')
assert formula['result']=='pass' and formula['all_mathematical_bodies_equal_after_only_documented_text_translations_and_whitespace_normalization']
for rel in results:
    source=(SRC/rel).read_text();target=(DST/rel).read_text()
    for row in formula['entries']:
        if row['file']==rel:
            assert source.count(row['source_math'])==target.count(row['translated_math'])==row['count']
            source=source.replace(row['source_math'],row['translated_math'])
    assert maths(source)==maths(target),rel
write(QA/'full_structure_check.json',{'result':'pass','source_tex_files':7,'math_fragments':1138,'all_anchors_and_environments_equal':True,'all_math_equal_after_only_exact_language_mappings':True,'checker_sha256':sha(ROOT/'scripts/check_translation.py'),'files':results})
for p in [*DST.rglob('*.tex'),*DST.rglob('*.bib')]:
    header='\n'.join(p.read_text().splitlines()[:3]);assert 'Apache' in header and '2026-11-17' in header,p
assert len(list(DST.rglob('*.tex')))==8 and len(list(DST.rglob('*.bib')))==1
assert (DST/'LICENSE').read_bytes()==(ROOT/'source_catalog/LICENSE').read_bytes()

reference=read(QA/'reference_translation_audit.json')
assert reference['reference_entries']==28 and reference['bilingual_booktitles']==10
assert reference['source_sha256']==sha(SRC/'refs.bib') and reference['translated_sha256']==sha(DST/'refs.bib')
fieldcheck=read(QA/'bibliography_field_check.json');assert fieldcheck['result']=='pass'
srcbib=(SRC/'refs.bib').read_text();dstbib=(DST/'refs.bib').read_text()
extras=Counter()
for row in reference['field_changes']:extras+=maths(row['translated'])-maths(row['original'])
assert maths(dstbib)==maths(srcbib)+extras
assert re.findall(r'https?://[^\s{}]+',srcbib)==re.findall(r'https?://[^\s{}]+',dstbib)
entrykeys=lambda text:re.findall(r'(?m)^@\w+\{([^,]+),',text)
assert entrykeys(srcbib)==entrykeys(dstbib) and len(entrykeys(srcbib))==28
write(QA/'bibliography_math_check.json',{'result':'pass','entries':28,'all_original_keys_and_urls_preserved':True,'original_math_fragments_removed':0,'math_fragments_duplicated_in_bilingual_fields':sum(extras.values()),'expected_duplicates':dict(extras)})

diagrams=[]
for rel,environment in [('sections/diagonal.tex','CD'),('sections/conclusion.tex','array')]:
    pattern=r'\\begin\{'+environment+r'\}.*?\\end\{'+environment+r'\}'
    source_diagrams=re.findall(pattern,(SRC/rel).read_text(),re.S)
    target_diagrams=re.findall(pattern,(DST/rel).read_text(),re.S)
    assert len(source_diagrams)==len(target_diagrams)==1
    adjusted=source_diagrams[0]
    changes=[]
    for entry in formula['entries']:
        if entry['file']==rel:
            for replacement in entry['replacements']:
                old,new=replacement['original_fragment'],replacement['translated_fragment']
                if old in adjusted:
                    assert adjusted.count(old)==replacement['count']
                    adjusted=adjusted.replace(old,new);changes.append(replacement)
    assert adjusted==target_diagrams[0]
    diagrams.append({'file':rel,'environment':environment,'source_code':source_diagrams[0],'translation_code':target_diagrams[0],'language_replacements':changes,'all_other_math_and_geometry_byte_identical':True})
assert len(diagrams)==2 and len(diagrams[0]['language_replacements'])==1 and not diagrams[1]['language_replacements']
write(QA/'native_figure_check.json',{'result':'pass','native_editable_figure_count':0,'native_editable_diagram_count':2,'geometry_and_math_labels_preserved_after_only_exact_arrow_prose_translation':True,'diagrams':diagrams})
pre=(DST/'main.tex').read_text();normal=(SRC/'main.tex').read_text()
names={'Theorem':'定理','Proposition':'命题','Lemma':'引理','Corollary':'推论','Definition':'定义','Remark':'注'}
for english,chinese in names.items():normal=normal.replace('{'+english+'}','{'+chinese+'}')
theorems=lambda text:re.findall(r'\\newtheorem\{[^\n]+',text)
assert theorems(normal)==theorems(pre) and r'\renewcommand{\proofname}{证明}' in pre
write(QA/'theorem_display_names_check.json',{'result':'pass','all_six_display_names_translated':True,'proof_name_translated':True,'shared_counters_and_numbering_preserved':True,'paper_sha256':sha(DST/'main.tex')})

semantic=read(QA/'semantic_review_index.json');assert semantic['result']=='pass' and semantic['all_translated_content_independently_reviewed']
assert len(semantic['files'])==9
for row in semantic['files']:assert sha(DST/row['file'])==row['translation_sha256']
for row in semantic['reports']:assert sha(QA/row['file'])==row['sha256']
assert read(QA/'final_english_review.json')['result']=='pass'
completion=read(QA/'translation_completion.json')
assert completion['all_sections_full_translation'] and completion['all_proofs_included'] and completion['source_proof_environments']==19
inputs=read(QA/'compilation_input_snapshot.json');assert len(inputs['files'])==9
for row in inputs['files']:assert sha(DST/row['file'])==row['sha256'],('Changed since compilation',row['file'])
assert all((DST/row['file']).stat().st_mtime<=(DST/'build_pass_5.txt').stat().st_mtime for row in inputs['files'])
log=(DST/'main.log').read_text()
bad=[line for line in log.splitlines() if re.search(r'^!|Overfull|Missing character|LaTeX Warning:|Package .* Warning:',line)]
assert not bad,bad
for n in [1,3,4,5]:assert 'Output written on main.pdf' in (DST/f'build_pass_{n}.txt').read_text()
assert 'error message' not in (DST/'main.blg').read_text()
aux=(DST/'main.aux').read_text()
labels=dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^{}]*)\}',aux))
sourcelabels=set(label for p in SRC.rglob('*.tex') for label in re.findall(r'\\label\{([^}]+)\}',p.read_text()))
assert set(labels)==sourcelabels and len(sourcelabels)==38
assert all(re.fullmatch(r'\d+(?:\.\d+)*',value) for value in labels.values())
assert r'\endcsname' not in aux
order=read(QA/'bibliography_order_check.json');assert order['original_citation_order_preserved'] and order['cited_entries']==23
bibcites=re.findall(r'(?m)^\\bibcite\{([^}]+)\}\{([^{}]+)\}$',aux)
bbl_keys=lambda text:re.findall(r'\\bibitem\{([^}]+)\}',text)
original_keys=bbl_keys((QA/'bibliography_order_original/original.bbl').read_text())
translated_keys=bbl_keys((DST/'main.bbl').read_text())
assert original_keys==translated_keys==order['keys'] and len(original_keys)==23
assert set(original_keys)==set(profile['cited_keys'])
assert bibcites==[(key,str(index)) for index,key in enumerate(original_keys,1)]
write(QA/'cross_reference_label_check.json',{'result':'pass','source_labels':38,'all_source_labels_present':True,'all_labels_resolve_to_numbers':True,'ordinary_label_values':labels,'all_bibliography_numbers_match_original_plain_style_order':True,'bibliography_numbers':bibcites,'uncited_database_keys':sorted(set(entrykeys(srcbib))-set(original_keys)),'undefined_reference_warnings':[],'aux_sha256':sha(DST/'main.aux')})
rendered=read(QA/'rendered_bibliography_math_audit.json')
assert rendered['result']=='pass' and rendered['all_rendered_entries_covered'] and rendered['rendered_entries_audited']==23
assert rendered['pdf_sha256']==sha(DST/'main.pdf') and rendered['bbl_sha256']==sha(DST/'main.bbl')

standalone=OUT/'018_素数2处的无限制pro模性_中文全译.pdf';shutil.copyfile(DST/'main.pdf',standalone)
manifest=read(ROOT/'publication_manifest.json');prior=[p for p in manifest['papers'] if p['sequence']<=17]
assert [p['sequence'] for p in prior]==list(range(1,18)) and sum(p['pages'] for p in prior)==1091
assert all(sha(Path(p['path']))==p['sha256'] for p in prior)
assert sha(Path(manifest['combined']['path']))==manifest['combined']['sha256']=='43dc2d60fcba3b356037a8f7dd45c5aa44e6d3dcdccd32a676555113fce6ff94'
sources=[Path(p['path']) for p in prior]+[standalone]
titles=[p['title_zh'] for p in prior]+['素数 2 处的无限制 pro-模性']
merged=fitz.open();toc=[];offset=0;inside=outside=0
for index,(path,title) in enumerate(zip(sources,titles),1):
    with fitz.open(path) as doc:
        merged.insert_pdf(doc,links=False);toc.append([1,f'第 {index:03d} 篇　{title}',offset+1]);toc.extend([[level+1,text,page+offset] for level,text,page in doc.get_toc()])
        for local,page in enumerate(doc):
            assert '\ufffd' not in page.get_text();assert abs(page.rect.width-595.276)<1 and abs(page.rect.height-841.89)<1
            for link in page.get_links():
                if link['kind']==fitz.LINK_URI:
                    new={'kind':fitz.LINK_URI,'from':link['from'],'uri':link['uri']};outside+=1
                elif link['kind'] in (fitz.LINK_GOTO,fitz.LINK_NAMED) and link.get('page',-1)>=0:
                    dest=link['page'];assert 0<=dest<len(doc);point=link['to']
                    if link['kind']==fitz.LINK_NAMED:point=point*doc[dest].transformation_matrix
                    assert -1<=point.x<=doc[dest].rect.width+1 and -1<=point.y<=doc[dest].rect.height+1
                    new={'kind':fitz.LINK_GOTO,'from':link['from'],'page':dest+offset,'to':point};inside+=1
                else:raise AssertionError(link)
                merged[offset+local].insert_link(new)
        offset+=len(doc)
merged.set_toc(toc);merged.set_metadata({'title':'OpenAI math 中文全译：第001至018篇','author':'OpenAI','subject':'固定源版本全文中文翻译；不构成独立证明验证','creator':'XeLaTeX / PyMuPDF'})
combined=OUT/'OpenAI_math_中文全译_第001至018篇_合订本.pdf'
assert combined != Path(manifest['combined']['path'])
merged.save(combined,garbage=4,deflate=True);merged.close()
with fitz.open(combined) as doc:
    assert len(doc)==offset;counts=Counter(link['kind'] for page in doc for link in page.get_links())
    assert counts[fitz.LINK_GOTO]==inside and counts[fitz.LINK_URI]==outside
    index=0
    for path in sources:
        with fitz.open(path) as source:
            for page in source:assert doc[index].get_text()==page.get_text();index+=1
    for page in doc:
        for link in page.get_links():
            if link['kind']==fitz.LINK_GOTO:
                n=link['page'];assert 0<=n<len(doc);assert -1<=link['to'].x<=doc[n].rect.width+1 and -1<=link['to'].y<=doc[n].rect.height+1
    combined_record={'path':str(combined),'filename':combined.name,'pages':len(doc),'bookmarks':len(doc.get_toc()),'internal_links':inside,'external_links':outside,'sha256':sha(combined)}
with fitz.open(standalone) as doc:
    counts=Counter(link['kind'] for page in doc for link in page.get_links())
    single_record={'sequence':18,'title_zh':titles[-1],'filename':standalone.name,'path':str(standalone),'pages':len(doc),'sha256':sha(standalone),'internal_links':counts[fitz.LINK_NAMED]+counts[fitz.LINK_GOTO],'external_links':counts[fitz.LINK_URI],'bookmarks':len(doc.get_toc())}
validation={'sequence':18,'checked_utc':datetime.now(timezone.utc).isoformat(),'source_commit':mapping['source_commit'],'source_original_pdf_pages':29,'main_sections':6,'subsections':15,'source_tex_files':7,'translated_tex_files':8,'translated_bib_files':1,'proof_environments':19,'body_math_fragments':1138,'source_labels':38,'all_anchors_and_environment_counts_equal':True,'all_body_mathematics_equal_after_documented_text_translation':True,'documented_natural_language_formula_changes':{'formulas':formula['formula_count'],'condition_words':formula['condition_count']},'references':{'database_entries':28,'cited_entries':23,'titles':28,'booktitles':10,'appendix_host_titles':1,'notes':7,'howpublished':2,'original_titles_retained':True,'chinese_titles_added':True,'original_math_fragments_removed':0,'math_fragments_duplicated_in_bilingual_fields':sum(extras.values())},'editable_figures':0,'editable_diagrams':2,'compiled_passes':{'xelatex':4,'bibtex':1},'errors_undefined_references_missing_glyphs_overfull_warnings':bad,'format':'ctexart default fonts; A4; 20 mm margins; 11 pt','combined_page_text_exactly_matches_source_pdfs':True,'combined_link_targets_valid':True,'standalone':single_record,'combined':combined_record,'visual_review':'pending complete-page reports','scope_note':'Translation, transcription and layout checks do not independently establish original mathematical claims.'}
write(QA/'final_validation.json',validation);write(QA/'prepared_publication_records.json',{'paper':single_record,'combined':combined_record})
print(json.dumps({'paper':single_record,'combined':combined_record,'checks':'passed'},ensure_ascii=False,indent=2))

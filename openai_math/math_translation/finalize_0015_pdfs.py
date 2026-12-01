#!/usr/bin/env python3
"""Validate manuscript015 in full and build linked standalone/cumulative PDFs."""
from collections import Counter
from datetime import datetime,timezone
from pathlib import Path
import hashlib,importlib.util,json,re,shutil
import fitz
ROOT=Path(__file__).resolve().parent;QA=ROOT/'qa/0015';SRC=QA/'source_parts';DST=ROOT/'translated/0015';OUT=ROOT.parent/'output'
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
spec=importlib.util.spec_from_file_location('checker',ROOT/'scripts/check_translation.py');checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
def maths(s):return Counter(re.sub(r'\s+','',checker.body(m)) for m in checker.MATH.finditer(s))
profile=read(QA/'source_structure_profile.json');mapping=read(QA/'source_mapping.json')
assert mapping['sequence']==15 and mapping['source_commit']=='4eaee87548250b2682affda7d05d947c05554bae'
assert len(mapping['source_files'])==12
for row in mapping['source_files']:
    rel=row['path'][len(mapping['source_dir'])+1:];p=ROOT/'original/0015'/rel;data=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['sha']
    if rel.startswith('build/'):assert data==(SRC/rel[6:]).read_bytes()
results={str(p.relative_to(SRC)):checker.compare(p,DST/p.relative_to(SRC)) for p in sorted(SRC.rglob('*.tex'))}
assert len(results)==10 and sum(r['source_math_fragments'] for r in results.values())==1861
assert profile['body_math_fragments']==1855 and profile['main_sections']==8 and profile['subsections']==21 and profile['proof_environments']==33
assert all(r['anchors_equal'] and r['environment_counts_equal'] for r in results.values())
formula=read(QA/'all_math_text_translations.json')
assert formula['result']=='pass' and formula['all_mathematical_bodies_equal_after_only_documented_text_translations_and_whitespace_normalization']
for rel in results:
    if rel=='references.tex':continue
    s=(SRC/rel).read_text();t=(DST/rel).read_text()
    for row in formula['entries']:
        if row['file']==rel:
            assert s.count(row['source_math'])==t.count(row['translated_math'])==row['count']
            s=s.replace(row['source_math'],row['translated_math'])
    assert maths(s)==maths(t),rel
write(QA/'full_structure_check.json',{'result':'pass','source_tex_files':10,'body_math_fragments':1855,'all_anchors_and_environments_equal':True,'all_body_math_equal_after_exact_language_mappings':True,'files':results})
for p in DST.rglob('*.tex'):
    header='\n'.join(p.read_text().splitlines()[:3]);assert 'Apache' in header and '2026-11-16' in header,p
assert len(list(DST.rglob('*.tex')))==11
assert (DST/'LICENSE').read_bytes()==(ROOT/'source_catalog/LICENSE').read_bytes()
reference=read(QA/'reference_translation_audit.json')
assert reference['result']=='pass' and reference['entries']==15 and reference['translated_work_titles']==16 and reference['translated_booktitles']==2
assert reference['source_sha256']==sha(SRC/'references.tex') and reference['translation_sha256']==sha(DST/'references.tex')
src_ref=(SRC/'references.tex').read_text();dst_ref=(DST/'references.tex').read_text()
notice='% 原稿遵循 Apache-2.0 许可；本文件附中文题名并翻译说明文字，2026-11-16。\n'
assert dst_ref.startswith(notice)
restored=dst_ref[len(notice):]
for change in reversed(reference['edits']):
    assert restored.count(change['translation'])==change['count']
    restored=restored.replace(change['translation'],change['source'])
assert restored==src_ref
extras=Counter()
for row in reference['edits']:extras+=maths(row['translation'])-maths(row['source'])
assert maths(dst_ref)==maths(src_ref)+extras and sum(extras.values())==6
assert re.findall(r'\\bibitem\{([^}]+)\}',src_ref)==re.findall(r'\\bibitem\{([^}]+)\}',dst_ref)==profile['bibliography_keys']
assert re.findall(r'https?://[^\s{}]+',src_ref)==re.findall(r'https?://[^\s{}]+',dst_ref)
assert profile['all_bibliography_entries_cited'] and len(profile['cited_keys'])==15
pre=(DST/'main.tex').read_text();original_pre=(SRC/'main.tex').read_text()
names={'Theorem':'定理','Proposition':'命题','Lemma':'引理','Corollary':'推论','Definition':'定义','Example':'例','Remark':'注'}
theorems=lambda s:re.findall(r'\\newtheorem\{[^\n]+',s)
normal=original_pre
for english,chinese in names.items():normal=normal.replace('{'+english+'}','{'+chinese+'}')
assert theorems(normal)==theorems(pre) and r'\renewcommand{\proofname}{证明}' in pre
write(QA/'theorem_display_names_check.json',{'result':'pass','all_seven_display_names_translated':True,'proof_name_translated':True,'shared_counters_and_numbering_preserved':True,'main_sha256':sha(DST/'main.tex')})
sem=read(QA/'semantic_review_index.json');assert sem['result']=='pass' and sem['all_translated_content_independently_reviewed']
assert len(sem['files'])==11
for r in sem['files']:assert sha(DST/r['file'])==r['translation_sha256']
for r in sem['reports']:assert sha(QA/r['file'])==r['sha256']
assert read(QA/'final_english_review.json')['result']=='pass'
completion=read(QA/'translation_completion.json');assert completion['all_sections_full_translation'] and completion['all_proofs_included'] and completion['source_proof_environments']==33
compiled_inputs=read(QA/'compilation_input_snapshot.json')
assert len(compiled_inputs['files'])==11
for row in compiled_inputs['files']:assert sha(DST/row['file'])==row['sha256'],('Edited since compilation',row['file'])
assert all((DST/row['file']).stat().st_mtime<=(DST/'build_pass_3.txt').stat().st_mtime for row in compiled_inputs['files'])
log=(DST/'main.log').read_text();bad=[l for l in log.splitlines() if re.search(r'^!|Overfull|Missing character|LaTeX Warning:|Package .* Warning:',l)];assert not bad,bad
for n in range(1,5):assert 'Output written on main.pdf' in (DST/f'build_pass_{n}.txt').read_text()
aux=(DST/'main.aux').read_text();auxlabels=set(re.findall(r'\\newlabel\{([^}]+)\}',aux))
sourcelabels=set(profile['source_labels'])
assert auxlabels==sourcelabels and r'\endcsname' not in aux
bibcites=re.findall(r'\\bibcite\{([^}]+)\}\{(\d+)\}',aux)
assert bibcites==list(zip(profile['bibliography_keys'],map(str,range(1,16))))
write(QA/'cross_reference_label_check.json',{'result':'pass','source_labels':len(sourcelabels),'all_source_labels_present':True,'bibliography_numbers_1_through_15_match_original_order':True,'undefined_reference_warnings':[],'aux_sha256':sha(DST/'main.aux')})
rendered=read(QA/'rendered_bibliography_math_audit.json');assert rendered['result']=='pass' and rendered['all_rendered_entries_covered'] and rendered['rendered_entries_audited']==15
assert rendered['pdf_sha256']==sha(DST/'main.pdf')

standalone=OUT/'015_由模ℓ_Milnor_K理论重构函数域_中文全译.pdf';shutil.copyfile(DST/'main.pdf',standalone)
manifest=read(ROOT/'publication_manifest.json');prior=[p for p in manifest['papers'] if p['sequence']<=14]
assert [p['sequence'] for p in prior]==list(range(1,15)) and sum(p['pages'] for p in prior)==1025
assert all(sha(Path(p['path']))==p['sha256'] for p in prior)
sources=[Path(p['path']) for p in prior]+[standalone];titles=[p['title_zh'] for p in prior]+['由模ℓ Milnor K理论重构函数域']
merged=fitz.open();toc=[];offset=0;inside=outside=0
for index,(path,title) in enumerate(zip(sources,titles),1):
    with fitz.open(path) as d:
        merged.insert_pdf(d,links=False);toc.append([1,f'第 {index:03d} 篇　{title}',offset+1]);toc.extend([[l+1,t,p+offset] for l,t,p in d.get_toc()])
        for local,p in enumerate(d):
            assert '\ufffd' not in p.get_text();assert abs(p.rect.width-595.276)<1 and abs(p.rect.height-841.89)<1
            for link in p.get_links():
                if link['kind']==fitz.LINK_URI:new={'kind':fitz.LINK_URI,'from':link['from'],'uri':link['uri']};outside+=1
                elif link['kind'] in (fitz.LINK_GOTO,fitz.LINK_NAMED) and link.get('page',-1)>=0:
                    dest=link['page'];assert 0<=dest<len(d);point=link['to']
                    if link['kind']==fitz.LINK_NAMED:point=point*d[dest].transformation_matrix
                    assert -1<=point.x<=d[dest].rect.width+1 and -1<=point.y<=d[dest].rect.height+1
                    new={'kind':fitz.LINK_GOTO,'from':link['from'],'page':dest+offset,'to':point};inside+=1
                else:raise AssertionError(link)
                merged[offset+local].insert_link(new)
        offset+=len(d)
merged.set_toc(toc);merged.set_metadata({'title':'OpenAI math 中文全译：第001至015篇','author':'OpenAI','subject':'固定源版本全文中文翻译；不构成独立证明验证','creator':'XeLaTeX / PyMuPDF'})
combined=OUT/'OpenAI_math_中文全译_第001至015篇_合订本.pdf'
assert combined != Path(manifest['combined']['path'])
merged.save(combined,garbage=4,deflate=True);merged.close()
with fitz.open(combined) as d:
    assert len(d)==offset;cnt=Counter(l['kind'] for p in d for l in p.get_links());assert cnt[fitz.LINK_GOTO]==inside and cnt[fitz.LINK_URI]==outside
    i=0
    for path in sources:
        with fitz.open(path) as s:
            for p in s:assert d[i].get_text()==p.get_text();i+=1
    for p in d:
        for l in p.get_links():
            if l['kind']==fitz.LINK_GOTO:
                n=l['page'];assert 0<=n<len(d);assert -1<=l['to'].x<=d[n].rect.width+1 and -1<=l['to'].y<=d[n].rect.height+1
    combined_record={'path':str(combined),'filename':combined.name,'pages':len(d),'bookmarks':len(d.get_toc()),'internal_links':inside,'external_links':outside,'sha256':sha(combined)}
with fitz.open(standalone) as d:
    cnt=Counter(l['kind'] for p in d for l in p.get_links())
    single_record={'sequence':15,'title_zh':titles[-1],'filename':standalone.name,'path':str(standalone),'pages':len(d),'sha256':sha(standalone),'internal_links':cnt[fitz.LINK_NAMED]+cnt[fitz.LINK_GOTO],'external_links':cnt[fitz.LINK_URI],'bookmarks':len(d.get_toc())}
validation={'sequence':15,'checked_utc':datetime.now(timezone.utc).isoformat(),'source_commit':mapping['source_commit'],'source_original_pdf_pages':36,'main_sections':8,'subsections':21,'source_tex_files':10,'translated_tex_files':11,'proof_environments':33,'body_math_fragments':1855,'source_labels':len(sourcelabels),'all_anchors_and_environment_counts_equal':True,'all_body_mathematics_equal_after_documented_text_translation':True,'documented_natural_language_formula_changes':{'formulas':formula['formula_count'],'condition_words':formula['condition_count']},'references':{'database_entries':15,'cited_entries':15,'titles':15,'appendix_titles':1,'booktitles':2,'original_titles_retained':True,'chinese_titles_added':True,'original_math_fragments_removed':0,'math_fragments_duplicated_in_bilingual_titles':6},'editable_figures':0,'mathematical_arrays':3,'compiled_passes':{'xelatex':4,'bibtex':0},'errors_undefined_references_missing_glyphs_overfull_warnings':bad,'format':'ctexart default fonts; A4; 20 mm margins; 11 pt','combined_page_text_exactly_matches_source_pdfs':True,'combined_link_targets_valid':True,'standalone':single_record,'combined':combined_record,'visual_review':'pending complete-page reports','scope_note':'Translation, transcription and layout checks do not independently establish original mathematical claims.'}
write(QA/'final_validation.json',validation);write(QA/'prepared_publication_records.json',{'paper':single_record,'combined':combined_record})
print(json.dumps({'paper':single_record,'combined':combined_record,'checks':'passed'},ensure_ascii=False,indent=2))

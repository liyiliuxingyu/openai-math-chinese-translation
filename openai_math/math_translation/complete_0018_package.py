#!/usr/bin/env python3
"""Package manuscript 018 after full QA and successful saves of both PDFs."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib, json, zipfile

ROOT=Path(__file__).resolve().parent;OUT=ROOT.parent/'output';QA=ROOT/'qa/0018';DST=ROOT/'translated/0018'
COMMIT='4eaee87548250b2682affda7d05d947c05554bae'
SUPPORT_FILES=['build_translations.py','render_qa.py','scripts/check_translation.py','translate_0018_references.py','scripts/check_0018_bibliography.py','prepare_0018_audit.py','collect_0018_formula_mappings.py','render_0018_complete.py','finalize_0018_pdfs.py','complete_0018_visual.py','complete_0018_package.py','record_0018_delivery.py']
BASELINE_EVIDENCE=['visual_review_a.json','visual_review_b.json','visual_review_c.json','visual_review_root.json','render_manifest.json','semantic_review_a.json','semantic_review_c.json','translated/refs.bib','translated/sections/hecke.tex']
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    # Validate required archive inputs before any progress or manifest write.
    for name in SUPPORT_FILES:assert (ROOT/name).is_file(),name
    for name in BASELINE_EVIDENCE:assert (QA/'drafts/before_layout'/name).is_file(),name
    assert sha(ROOT/'scripts/check_translation.py')=='53893b8ffd2c1562a27d886cec21e25944f357139184ae04663285dbd4eca7b0'
    validation=read(QA/'final_validation.json');visual=validation['visual_review'];formula=read(QA/'all_math_text_translations.json')
    assert validation['sequence']==18 and validation['source_commit']==COMMIT and validation['source_original_pdf_pages']==29
    assert validation['main_sections']==6 and validation['subsections']==15 and validation['proof_environments']==19
    assert validation['source_tex_files']==7 and validation['translated_tex_files']==8 and validation['translated_bib_files']==1
    assert validation['body_math_fragments']==1138 and validation['source_labels']==38
    assert validation['all_anchors_and_environment_counts_equal'] and validation['all_body_mathematics_equal_after_documented_text_translation']
    assert validation['combined_page_text_exactly_matches_source_pdfs'] and validation['combined_link_targets_valid']
    assert not validation['errors_undefined_references_missing_glyphs_overfull_warnings']
    assert isinstance(visual,dict) and visual['result']=='pass' and not visual['unresolved_issues']
    assert visual['pages_actually_viewed']==list(range(1,validation['standalone']['pages']+1))
    assert formula['result']=='pass' and formula['all_mathematical_bodies_equal_after_only_documented_text_translations_and_whitespace_normalization']
    assert formula['formula_count']==5 and formula['condition_count']==6
    assert validation['documented_natural_language_formula_changes']=={'formulas':5,'condition_words':6}
    refs=validation['references']
    assert {key:refs[key] for key in ['database_entries','cited_entries','titles','booktitles','notes','howpublished']}=={'database_entries':28,'cited_entries':23,'titles':28,'booktitles':10,'notes':7,'howpublished':2}
    bibliography=read(QA/'bibliography_field_check.json')
    assert bibliography['result']=='pass' and bibliography['fields']=={'title':28,'booktitle':10,'note':7,'howpublished':2}
    assert bibliography['exact_original_source_restored'] and bibliography['mathematics_in_all_original_and_translated_fields_equal']
    audit=read(QA/'reference_translation_audit.json')
    assert audit['result']=='pass' and len(audit['field_changes'])==47 and audit['translated_sha256']==sha(DST/'refs.bib')
    rendered=read(QA/'rendered_bibliography_math_audit.json')
    assert rendered['result']=='pass' and rendered['rendered_entries_audited']==23 and rendered['pdf_sha256']==sha(DST/'main.pdf')
    semantic=read(QA/'semantic_review_index.json');assert semantic['result']=='pass' and semantic['all_translated_content_independently_reviewed']
    for row in semantic['files']:assert row['translation_sha256']==sha(DST/row['file'])
    for row in semantic['reports']:assert row['sha256']==sha(QA/row['file'])
    assert read(QA/'final_english_review.json')['result']=='pass'
    native=read(QA/'native_figure_check.json')
    assert native['result']=='pass' and native['native_editable_figure_count']==0 and native['native_editable_diagram_count']==2
    assert native['geometry_and_math_labels_preserved_after_only_exact_arrow_prose_translation']
    assert {row['environment'] for row in native['diagrams']}=={'CD','array'}
    assert all(row['all_other_math_and_geometry_byte_identical'] for row in native['diagrams'])
    completion=read(QA/'translation_completion.json')
    assert completion['source_proof_environments']==19 and completion['all_sections_full_translation'] and completion['all_proofs_included']
    records=read(QA/'prepared_publication_records.json');receipts=read(ROOT/'library_0018_pdf_receipts.json')['results']
    assert len(receipts)==2 and all(row['status']=='succeeded' and row['local_metadata_applied'] for row in receipts)
    for record in records.values():
        assert sha(Path(record['path']))==record['sha256']
        matches=[row for row in receipts if row['local_path']==record['path']];assert len(matches)==1
        record['library_file_id']=matches[0]['library_file_id'];record['library_url']='https://chatgpt.com/library?file_id='+matches[0]['library_file_id']+'&account_id=personal'
    assert records['paper']['sequence']==18 and records['paper']['title_zh']=='素数 2 处的无限制 pro-模性'
    assert records['paper']['filename']=='018_素数2处的无限制pro模性_中文全译.pdf'
    assert records['paper']['sha256']==sha(DST/'main.pdf')==visual['pdf_sha256']
    for record_key,validation_key in [('paper','standalone'),('combined','combined')]:
        for field in ['path','filename','pages','sha256']:assert records[record_key][field]==validation[validation_key][field]
    catalog=read(ROOT/'source_catalog/catalog.json');assert len(catalog)==721
    item=next(p for p in catalog if p['sequence']==18);next_item=next(p for p in catalog if p['sequence']==19)
    assert item['title_en']=='Unrestricted pro-modularity at the prime two' and len(item['source_files'])==10
    assert next_item['title_en']=='The Dimension of the Two-Adic Hecke Algebra at Odd Level'
    assert len([row for row in item['source_files'] if row['path'].endswith('.tex')])==7
    assert len([row for row in item['source_files'] if row['path'].endswith('.bib')])==1
    assert all('/build/source/' in row['path'] for row in item['source_files'] if row['path'].endswith(('.tex','.bib')))
    for row in item['source_files']:
        data=(ROOT/'original/0018'/row['path'][len(item['source_dir'])+1:]).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['sha']
    translated=sorted(str(p.relative_to(DST)) for p in DST.rglob('*') if p.suffix in {'.tex','.bib'})
    assert len(translated)==9 and len([name for name in translated if name.endswith('.tex')])==8
    assert (DST/'LICENSE').read_bytes()==(ROOT/'source_catalog/LICENSE').read_bytes()
    retained=read(QA/'progress_version_at_start.json');assert retained['version_id']=='14'
    progress_output=OUT/'OpenAI_math_全库翻译进度_721篇.json'
    saved=read(ROOT/'saved_deliverables.json');assert len(saved)==48
    old=[row for row in saved if row['local_path']==str(progress_output)];assert len(old)==1
    assert old[0]['library_file_id']==retained['library_file_id'] and old[0]['current_version_number']==14
    manifest=read(ROOT/'publication_manifest.json');prior=[p for p in manifest['papers'] if p['sequence']<=17]
    assert [p['sequence'] for p in prior]==list(range(1,18)) and sum(p['pages'] for p in prior)==1091
    assert sha(Path(manifest['combined']['path']))==manifest['combined']['sha256']
    assert records['paper']['pages']==27 and records['combined']['pages']==1091+records['paper']['pages']==1118
    progress=read(ROOT/'progress.json');assert progress['source_commit']==COMMIT and progress['finished_papers']==17 and progress['next_sequence']==18
    assert progress['catalog_manuscripts']==721 and progress['result_families']==373
    assert progress['total_translated_pdf_pages']==1091 and sum(p['status']=='complete' for p in catalog)==17
    now=datetime.now(timezone.utc).isoformat()
    manifest.setdefault('previous_combined',[]).append(manifest['combined']);manifest['combined']=records['combined'];manifest['papers']=prior+[records['paper']]
    item.update({'status':'complete','title_zh':records['paper']['title_zh'],'original_pages':29,'translated_pages':records['paper']['pages'],'output_pdf':records['paper']['path'],'completed_tex_files':[f for f in translated if f.endswith('.tex')],'completed_bibliography_files':['refs.bib'],'validation':{'compiled':True,'visual_review':True,'complete_document':True,'math_and_references_checked':True,'independent_proof_verification':False},'completed_utc':now,'library_file_id':records['paper']['library_file_id'],'library_url':records['paper']['library_url']})
    progress.update({'finished_papers':18,'active_batch':[],'next_sequence':19,'last_updated_utc':now,'state':'in_progress','remaining_current_catalog_papers':703,'completed_sequences':list(range(1,19)),'next_paper':next_item['title_en'],'total_translated_pdf_pages':records['combined']['pages'],'combined_pdf':records['combined']})
    assert sum(p['status']=='complete' for p in catalog)==18
    assert progress['total_translated_pdf_pages']==sum(p['pages'] for p in manifest['papers'])
    completion['publication_status']='Complete full translation, all proofs and references, formula checks, independent source-to-translation review, compilation and complete-page visual review; no independent verification of the original proof.'
    status={'sequence':18,'state':'complete','files':{f:'complete' for f in translated},'completed_utc':now,'pdf_sha256':records['paper']['sha256'],'translated_pages':records['paper']['pages'],'note':'Six sections, fifteen numbered subsections, nineteen proof environments and all arguments outside them fully translated. All 28 database work titles, 10 collected-volume titles, 7 note fields including an appendix-host title, and 2 howpublished prose fields translated (47 fields); 23 records cited. Two native editable CD/array diagrams preserved, with the CD arrow prose translated by an exact formula mapping; no figure environments.'}
    write(ROOT/'publication_manifest.json',manifest);write(ROOT/'source_catalog/catalog.json',catalog);write(ROOT/'progress.json',progress)
    write(QA/'translation_completion.json',completion);write(QA/'translation_status.json',status)
    public=dict(progress);public['状态说明']={'complete':'全文翻译、公式与引用检查、PDF编译和排版检查已完成','translation_in_progress':'翻译进行中，尚未满足全文交付条件','source_downloaded_pending_translation':'原文已备齐，尚未翻译','pending':'待翻译'}
    keys=['sequence','family_id','family_title','title_en','source_dir','pdf_path','status','source_commit','title_zh','original_pages','translated_pages','library_file_id','library_url']
    public['papers']=[{key:p[key] for key in keys if key in p} for p in catalog];public['deliverables']=manifest;write(progress_output,public)
    readme=f'''OpenAI math 第018篇中文全译：阅读与编译说明

论文：素数 2 处的无限制 pro-模性
原题：Unrestricted pro-modularity at the prime two
作者：OpenAI
原稿日期：2026年10月6日；中文翻译与排版日期：2026年11月17日。
原稿29页；中文全译{records['paper']['pages']}页。
来源：https://github.com/openai/math/tree/{COMMIT}/{item['source_dir']}
固定提交：{COMMIT}
许可：Apache License 2.0，全文见LICENSE；每个译文文件均标注修改声明。

一、完整性与核查范围
完整翻译6节正文、15个编号小节、19个proof环境中的完整证明及全部环境外论证。
7个原始TeX文件中的1138个数学片段完整核对；{formula['formula_count']}条完整公式中的{formula['condition_count']}处自然语言翻译均有精确可逆的原译映射。
公共检查器保持原样；严格检查仅允许明确记录的文字翻译和空白规范化。
全部38个原文标签均能解析，标签及其引用编号与原文一致。
数据库28条参考文献保留原题、作者、出版信息与URL，附28个工作中文题名、10个文集中文题名、7个说明字段译文（包括1个附录所属论文题名）和2个howpublished字段文字译文，共47个译字段。
正文实际引用23条，保留原稿的引用范围；BibTeX的引文标签与条目顺序和原文生成结果相同。
双语题名中的数学片段逐项核对，未删除原题中的任何数学记号。
原稿两幅交换图分别采用amscd的CD环境和数学array环境，均保持原生可编辑；CD箭头中的自然语言由完整公式映射精确汉化，其余数学标签和几何代码逐字节保留。原稿没有figure环境或外部图文件。
10个原始文件均与固定目录的Git blob标识吻合；原文副本保持原语言。
译文经过独立逐句交叉审校、四轮XeLaTeX和一轮BibTeX编译。中文PDF全部27页均有实际完整目视证据；最终修订的4页重新逐张查看，其余23页经PNG逐字节一致核验保留旧版本的实际查看证据。
最终无编译错误、未解析引用、缺失字符或溢出版心警告。
译稿保留原稿的数学结论与论证表述。翻译、转录与排版核查不构成对原稿数学结论的独立验证。

二、文件结构
translated/0018/：8个中文TeX文件（入口main.tex，含额外译者说明）、1个双语refs.bib文件及许可证。
originals/：保留原仓库目录结构；原始README、build/source/中的7个TeX和1个refs.bib、原始PDF，共10个文件。
output/：本篇中文全译PDF。
qa/0018/：完整性、数学、引用、独立语义审校及逐页视觉核查记录。
source_catalog/：721篇稿件、373个结果族的固定目录；历史和撤回版本另行记录。
progress.json和publication_manifest.json：累计进度、交付文件和下一篇位置。

三、编译
采用ctexart默认字体、11pt、A4、20毫米页边距。
使用包含ctex、xeCJK、Fandol、amscd及文中标准宏包的TeX Live。
在translated/0018目录依次执行：
  xelatex -interaction=nonstopmode -halt-on-error main.tex
  bibtex main
  xelatex -interaction=nonstopmode -halt-on-error main.tex
  xelatex -interaction=nonstopmode -halt-on-error main.tex
  xelatex -interaction=nonstopmode -halt-on-error main.tex
或在本包根目录运行：python3 build_translations.py 0018

四、续译
已完成第001至018篇，18/721篇；尚余703篇；合订本累计{records['combined']['pages']}页。
下一篇第019篇：奇数级 2 进 Hecke 代数的维数
原题：{next_item['title_en']}
原稿路径：{next_item['pdf_path']}
仅当全文、全部证明和文献、公式引用、编译、独立对照及排版检查均完成时才标记complete。
'''
    readme_path=ROOT/'README_第018篇_阅读与编译说明.txt';readme_path.write_text(readme)
    entries={}
    def add(path,arc=None):
        assert path.is_file(),path
        name=arc or str(path.relative_to(ROOT));assert name not in entries;entries[name]=path
    for name in translated:add(DST/name)
    add(DST/'LICENSE')
    for row in item['source_files']:add(ROOT/'original/0018'/row['path'][len(item['source_dir'])+1:],'originals/'+row['path'])
    for name in ['LICENSE','catalog.json','snapshot.json','CONTENTS.md','README.md','history.md','extra_pdfs.json','preprints_tree_nosizes.json']:add(ROOT/'source_catalog'/name)
    add(ROOT/'source_catalog/LICENSE','LICENSE')
    for name in ['progress.json','publication_manifest.json']+SUPPORT_FILES:add(ROOT/name)
    add(readme_path,'README_阅读与编译说明.txt');add(Path(records['paper']['path']),'output/'+records['paper']['filename'])
    for path in sorted((QA/'source_parts').rglob('*')):
        if path.suffix in {'.tex','.bib'}:add(path)
    exclude={'archive_contents.json','package_verification.json','prepared_publication_records.json','progress_version_at_start.json','english_scan_candidates.json','prebuild_structure_check.json','check_root_preliminary.json'}
    for path in sorted(QA.glob('*.json')):
        if path.name not in exclude and not any(term in path.stem for term in ['partial','draft','baseline','_raw']):add(path)
    for name in BASELINE_EVIDENCE:add(QA/'drafts/before_layout'/name)
    assert sum(name.startswith('translated/0018/') and name.endswith('.tex') for name in entries)==8
    assert sum(name.startswith('translated/0018/') and name.endswith('.bib') for name in entries)==1
    assert sum(name.startswith('originals/') for name in entries)==10
    archive=OUT/'OpenAI_math_第018篇_译稿与续译清单.zip'
    write(QA/'archive_contents.json',{'filename':archive.name,'completed_sequence':18,'full_translated_tex_files':8,'full_translated_bib_files':1,'original_files':10,'files':[{'path':name,'size_bytes':path.stat().st_size,'sha256':sha(path)} for name,path in sorted(entries.items())],'note':'Own checksum omitted. Source copies are verbatim original text. Only the explicitly listed prior review JSONs, render manifest, and refs/hecke layout baselines are retained from drafts; page PNGs, old PDFs, other drafts, compilation caches and runtime files are excluded.'});add(QA/'archive_contents.json')
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for name,path in sorted(entries.items()):z.write(path,name)
    with zipfile.ZipFile(archive) as z:assert z.testzip() is None and len(z.namelist())==len(entries)
    write(QA/'package_verification.json',{'filename':archive.name,'files':len(entries),'bytes':archive.stat().st_size,'sha256':sha(archive),'zip_crc_check':'pass','translated_tex_files':8,'translated_bib_files':1,'source_files_verified_against_git_blob_ids':10})
    write(ROOT/'upload_0018_sources_request.json',{'uploads':[{'local_path':str(archive),'purpose':'create_library_file','library_artifact_type':'other'},{'local_path':str(progress_output),'purpose':'replace_library_file','library_file_id':retained['library_file_id'],'expected_current_version':14,'version_reason':'完成第018篇全文，累计18/721篇，下一篇019；更新单篇和合订本。'}]})
    print(json.dumps({'completed':18,'remaining':703,'next':19,'pages':records['combined']['pages'],'archive_files':len(entries),'archive_bytes':archive.stat().st_size},ensure_ascii=False))

if __name__=='__main__':main()

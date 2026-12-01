#!/usr/bin/env python3
"""Publish progress and package manuscript014 only after all QA/PDF-save gates."""
from datetime import datetime,timezone
from pathlib import Path
import hashlib,json,re,zipfile
ROOT=Path(__file__).resolve().parent;OUT=ROOT.parent/'output';QA=ROOT/'qa/0014';DST=ROOT/'translated/0014'
COMMIT='4eaee87548250b2682affda7d05d947c05554bae'
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    validation=read(QA/'final_validation.json');visual=validation['visual_review'];formula=read(QA/'all_math_text_translations.json')
    assert validation['sequence']==14 and validation['source_commit']==COMMIT
    assert validation['source_original_pdf_pages']==41 and validation['main_sections']==8 and validation['proof_environments']==25
    assert validation['source_tex_files']==13 and validation['translated_tex_files']==14 and validation['body_math_fragments']==1774
    assert validation['all_anchors_and_environment_counts_equal'] and validation['all_body_mathematics_equal_after_documented_text_translation']
    assert validation['combined_page_text_exactly_matches_source_pdfs'] and validation['combined_link_targets_valid']
    assert not validation['errors_undefined_references_missing_glyphs_overfull_warnings']
    assert isinstance(visual,dict) and visual['result']=='pass' and not visual['unresolved_issues']
    assert visual['pages_actually_viewed']==list(range(1,validation['standalone']['pages']+1))
    assert formula['result']=='pass' and formula['all_mathematical_bodies_equal_after_only_documented_text_translations_and_whitespace_normalization']
    rendered=read(QA/'rendered_bibliography_math_audit.json');assert rendered['result']=='pass' and rendered['rendered_entries_audited']==17
    assert rendered['pdf_sha256']==sha(DST/'paper.pdf')
    sem=read(QA/'semantic_review_index.json');assert sem['result']=='pass' and sem['all_translated_content_independently_reviewed']
    for r in sem['files']:assert r['translation_sha256']==sha(DST/r['file'])
    for r in sem['reports']:assert r['sha256']==sha(QA/r['file'])
    assert read(QA/'final_english_review.json')['result']=='pass'
    completion=read(QA/'translation_completion.json');assert completion['source_proof_environments']==25 and completion['all_sections_full_translation'] and completion['all_proofs_included']
    records=read(QA/'prepared_publication_records.json');receipts=read(ROOT/'library_0014_pdf_receipts.json')['results']
    assert len(receipts)==2 and all(r['status']=='succeeded' and r['local_metadata_applied'] for r in receipts)
    for record in records.values():
        assert sha(Path(record['path']))==record['sha256']
        matches=[r for r in receipts if r['local_path']==record['path']];assert len(matches)==1
        record['library_file_id']=matches[0]['library_file_id'];record['library_url']='https://chatgpt.com/library?file_id='+matches[0]['library_file_id']+'&account_id=personal'
    assert records['paper']['sha256']==sha(DST/'paper.pdf')==visual['pdf_sha256']
    cat=read(ROOT/'source_catalog/catalog.json');assert len(cat)==721
    item=next(p for p in cat if p['sequence']==14);nxt=next(p for p in cat if p['sequence']==15)
    assert item['title_en']=='The Deligne-Drinfeld conjecture' and len(item['source_files'])==15
    assert nxt['title_en']=='Reconstruction of Function Fields from Mod-ℓ Milnor K-Theory'
    for f in item['source_files']:
        p=ROOT/'original/0014'/'/'.join(f['path'].split('/')[2:]);data=p.read_bytes()
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==f['sha']
    translated=sorted(str(p.relative_to(DST)) for p in DST.rglob('*.tex'));assert len(translated)==14
    assert (DST/'LICENSE').read_bytes()==(ROOT/'source_catalog/LICENSE').read_bytes()
    retained=read(QA/'progress_version_at_start.json');assert retained['version_id']=='10'
    progress_output=OUT/'OpenAI_math_全库翻译进度_721篇.json'
    old=[r for r in read(ROOT/'saved_deliverables.json') if r['local_path']==str(progress_output)];assert len(old)==1
    assert old[0]['library_file_id']==retained['library_file_id'] and old[0]['current_version_number']==int(retained['version_id'])
    manifest=read(ROOT/'publication_manifest.json');prior=[p for p in manifest['papers'] if p['sequence']<=13]
    assert [p['sequence'] for p in prior]==list(range(1,14)) and sum(p['pages'] for p in prior)==987
    assert records['combined']['pages']==987+records['paper']['pages']
    progress=read(ROOT/'progress.json');assert progress['source_commit']==COMMIT
    assert progress['finished_papers']==13 and progress['next_sequence']==14
    now=datetime.now(timezone.utc).isoformat()
    manifest.setdefault('previous_combined',[]).append(manifest['combined']);manifest['combined']=records['combined'];manifest['papers']=prior+[records['paper']]
    item.update({'status':'complete','title_zh':records['paper']['title_zh'],'original_pages':41,'translated_pages':records['paper']['pages'],'output_pdf':records['paper']['path'],'completed_tex_files':translated,'completed_bibliography_files':['references.tex'],'validation':{'compiled':True,'visual_review':True,'complete_document':True,'math_and_references_checked':True,'independent_proof_verification':False},'completed_utc':now,'library_file_id':records['paper']['library_file_id'],'library_url':records['paper']['library_url']})
    progress.update({'finished_papers':14,'active_batch':[],'next_sequence':15,'last_updated_utc':now,'state':'in_progress','remaining_current_catalog_papers':707,'completed_sequences':list(range(1,15)),'next_paper':nxt['title_en'],'total_translated_pdf_pages':records['combined']['pages'],'combined_pdf':records['combined']})
    assert sum(p['status']=='complete' for p in cat)==14
    assert progress['total_translated_pdf_pages']==sum(p['pages'] for p in manifest['papers'])
    completion['publication_status']='Complete full translation, proofs, references, formula checks, independent source-to-translation review, compilation and complete-page visual review; no independent verification of the original proof.'
    status={'sequence':14,'state':'complete','files':{f:'complete' for f in translated},'completed_utc':now,'pdf_sha256':records['paper']['sha256'],'translated_pages':records['paper']['pages'],'note':'All eight sections, all 25 proof environments and all arguments outside them, two editable figures, all 17 references and one book title translated and reviewed.'}
    write(ROOT/'publication_manifest.json',manifest);write(ROOT/'source_catalog/catalog.json',cat);write(ROOT/'progress.json',progress)
    write(QA/'translation_completion.json',completion);write(QA/'translation_status.json',status)
    public=dict(progress);public['状态说明']={'complete':'全文翻译、公式与引用检查、PDF编译和排版检查已完成','translation_in_progress':'翻译进行中，尚未满足全文交付条件','source_downloaded_pending_translation':'原文已备齐，尚未翻译','pending':'待翻译'}
    keys=['sequence','family_id','family_title','title_en','source_dir','pdf_path','status','source_commit','title_zh','original_pages','translated_pages','library_file_id','library_url']
    public['papers']=[{k:p[k] for k in keys if k in p} for p in cat];public['deliverables']=manifest;write(progress_output,public)
    readme=f'''OpenAI math 第014篇中文全译：阅读与编译说明

论文：Deligne–Drinfeld 猜想
原题：The Deligne-Drinfeld conjecture
作者：OpenAI
原稿日期：2026年9月23日；中文翻译与排版日期：2026年11月16日。
原稿41页；中文全译{records['paper']['pages']}页。
来源：https://github.com/openai/math/tree/{COMMIT}/{item['source_dir']}
固定提交：{COMMIT}
许可：Apache License 2.0，全文见LICENSE；每个译文文件均标注修改声明。

一、完整性与核查范围
本篇含8节正文、16个小节、25个proof环境中的完整证明以及环境外的完整论证。
正文的1774个数学片段已逐项核对；{formula['formula_count']}条完整公式中的{formula['condition_count']}处自然语言内容作了有明确源译映射的中文翻译。
公共检查器保持原样；更严格的检查仅允许记录中的文字替换与空白规范化，核对整个数学式本体。
全部123个原文标签及其引用、环境数量均保留；无缺失字符、溢出版心或未解析引用警告。
两个原生TikZ示意图可编辑，几何结构与数学标记保持原样，全部图注及说明文字译为中文。
17条参考文献均保留原题、作者、出版信息及URL，附17个中文题名与1个文集中文题名；17条均在正文引用。
双语题名重复3个数学片段，未删除任何原题中的数学记号，文献条目顺序与数字编号保持不变。
15个原始文件的字节内容均与固定目录Git blob标识吻合；完整源码副本保留原文语言。
全部译文经过独立交叉审校，四轮XeLaTeX编译及每一页的实际视觉检查。
本译稿保留原稿的数学结论和论证表述；翻译、转录与排版核查不构成对原稿数学结论的独立验证。

二、文件结构
translated/0014/：14个中文TeX文件（入口paper.tex，含额外译者说明）及许可证。
originals/：固定版本的README、13个TeX及原始PDF，共15个文件。
output/：本篇中文全译PDF。
qa/0014/：完整性、公式、引用、原生图、独立语义审校和逐页视觉核查记录。
source_catalog/：721篇稿件、373个结果族的固定目录；历史与撤回版本单独记录。
progress.json及publication_manifest.json：累计进度、已交付文件信息与下一篇位置。

三、编译
文档使用ctexart默认字体、11pt、A4、20毫米页边距。
使用具有ctex、xeCJK、Fandol、TikZ及文中标准宏包的TeX Live。
在translated/0014目录连续运行四次：
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
或在本包根目录运行：python3 build_translations.py 0014
参考文献直接写于references.tex，无需BibTeX。

四、续译
已完成第001至014篇，14/721篇；尚余707篇；合订本累计{records['combined']['pages']}页。
下一篇第015篇：{nxt['title_en']}
中文题名：由模ℓ Milnor K理论重构函数域。
原稿路径：{nxt['pdf_path']}
只有全文、所有证明与文献、公式引用、编译、独立对照和排版检查全部完成后才标记complete。
'''
    readme_path=ROOT/'README_第014篇_阅读与编译说明.txt';readme_path.write_text(readme)
    entries={}
    def add(p,arc=None):
        assert p.is_file(),p
        name=arc or str(p.relative_to(ROOT));assert name not in entries;entries[name]=p
    for f in translated:add(DST/f)
    add(DST/'LICENSE')
    for f in item['source_files']:add(ROOT/'original/0014'/'/'.join(f['path'].split('/')[2:]),'originals/'+f['path'])
    for name in ['LICENSE','catalog.json','snapshot.json','CONTENTS.md','README.md','history.md','extra_pdfs.json','preprints_tree_nosizes.json']:add(ROOT/'source_catalog'/name)
    add(ROOT/'source_catalog/LICENSE','LICENSE')
    for name in ['progress.json','publication_manifest.json','build_translations.py','render_qa.py','scripts/check_translation.py','prepare_0014_sources_checks.py','translate_0014_references_figures.py','prepare_0014_audit.py','collect_0014_formula_mappings.py','render_0014_complete.py','finalize_0014_pdfs.py','complete_0014_visual.py','complete_0014_package.py']:add(ROOT/name)
    add(readme_path,'README_阅读与编译说明.txt');add(Path(records['paper']['path']),'output/'+records['paper']['filename'])
    for p in sorted((QA/'source_parts').rglob('*.tex')):add(p)
    exclude={'archive_contents.json','package_verification.json','prepared_publication_records.json','progress_version_at_start.json','root_review_baseline.json','english_scan_candidates.json','prebuild_structure_check.json'}
    for p in sorted(QA.glob('*.json')):
        if p.name not in exclude and not any(s in p.stem for s in ['partial','draft','baseline','_raw']):add(p)
    assert sum(n.startswith('translated/0014/') and n.endswith('.tex') for n in entries)==14
    assert sum(n.startswith('originals/') for n in entries)==15
    archive=OUT/'OpenAI_math_第014篇_译稿与续译清单.zip'
    write(QA/'archive_contents.json',{'filename':archive.name,'completed_sequence':14,'full_translated_tex_files':14,'original_files':15,'files':[{'path':n,'size_bytes':p.stat().st_size,'sha256':sha(p)} for n,p in sorted(entries.items())],'note':'Own checksum omitted. Source copies are verbatim original text; drafts, page PNGs, compilation caches and runtime files excluded.'});add(QA/'archive_contents.json')
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for name,p in sorted(entries.items()):z.write(p,name)
    with zipfile.ZipFile(archive) as z:assert z.testzip() is None and len(z.namelist())==len(entries)
    write(QA/'package_verification.json',{'filename':archive.name,'files':len(entries),'bytes':archive.stat().st_size,'sha256':sha(archive),'zip_crc_check':'pass','translated_tex_files':14,'source_files_verified_against_git_blob_ids':15})
    write(ROOT/'upload_0014_sources_request.json',{'uploads':[{'local_path':str(archive),'purpose':'create_library_file','library_artifact_type':'other'},{'local_path':str(progress_output),'purpose':'replace_library_file','library_file_id':retained['library_file_id'],'expected_current_version':int(retained['version_id']),'version_reason':'完成第014篇全文，累计14/721篇，下一篇015；更新单篇和合订本。'}]})
    print(json.dumps({'completed':14,'remaining':707,'next':15,'pages':records['combined']['pages'],'archive_files':len(entries),'archive_bytes':archive.stat().st_size},ensure_ascii=False))
if __name__=='__main__':main()

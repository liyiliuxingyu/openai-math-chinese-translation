#!/usr/bin/env python3
"""Package complete manuscript015 after independent checks and both PDF saves."""
from datetime import datetime,timezone
from pathlib import Path
import hashlib,json,zipfile
ROOT=Path(__file__).resolve().parent;OUT=ROOT.parent/'output';QA=ROOT/'qa/0015';DST=ROOT/'translated/0015'
COMMIT='4eaee87548250b2682affda7d05d947c05554bae'
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    v=read(QA/'final_validation.json');visual=v['visual_review'];formula=read(QA/'all_math_text_translations.json')
    assert v['sequence']==15 and v['source_commit']==COMMIT and v['source_original_pdf_pages']==36
    assert v['main_sections']==8 and v['subsections']==21 and v['proof_environments']==33
    assert v['source_tex_files']==10 and v['translated_tex_files']==11 and v['body_math_fragments']==1855 and v['source_labels']==68
    assert v['all_anchors_and_environment_counts_equal'] and v['all_body_mathematics_equal_after_documented_text_translation']
    assert v['combined_page_text_exactly_matches_source_pdfs'] and v['combined_link_targets_valid']
    assert not v['errors_undefined_references_missing_glyphs_overfull_warnings']
    assert isinstance(visual,dict) and visual['result']=='pass' and not visual['unresolved_issues']
    assert visual['pages_actually_viewed']==list(range(1,v['standalone']['pages']+1))
    assert formula['result']=='pass' and formula['all_mathematical_bodies_equal_after_only_documented_text_translations_and_whitespace_normalization']
    rendered=read(QA/'rendered_bibliography_math_audit.json');assert rendered['result']=='pass' and rendered['rendered_entries_audited']==15 and rendered['pdf_sha256']==sha(DST/'main.pdf')
    sem=read(QA/'semantic_review_index.json');assert sem['result']=='pass' and sem['all_translated_content_independently_reviewed']
    for row in sem['files']:assert row['translation_sha256']==sha(DST/row['file'])
    for row in sem['reports']:assert row['sha256']==sha(QA/row['file'])
    assert read(QA/'final_english_review.json')['result']=='pass'
    completion=read(QA/'translation_completion.json');assert completion['source_proof_environments']==33 and completion['all_sections_full_translation'] and completion['all_proofs_included']
    records=read(QA/'prepared_publication_records.json');receipts=read(ROOT/'library_0015_pdf_receipts.json')['results']
    assert len(receipts)==2 and all(r['status']=='succeeded' and r['local_metadata_applied'] for r in receipts)
    for record in records.values():
        assert sha(Path(record['path']))==record['sha256']
        matches=[r for r in receipts if r['local_path']==record['path']];assert len(matches)==1
        record['library_file_id']=matches[0]['library_file_id'];record['library_url']='https://chatgpt.com/library?file_id='+matches[0]['library_file_id']+'&account_id=personal'
    assert records['paper']['sha256']==sha(DST/'main.pdf')==visual['pdf_sha256']
    cat=read(ROOT/'source_catalog/catalog.json');assert len(cat)==721
    item=next(p for p in cat if p['sequence']==15);nxt=next(p for p in cat if p['sequence']==16)
    assert item['title_en']=='Reconstruction of Function Fields from Mod-ℓ Milnor K-Theory' and len(item['source_files'])==12
    assert nxt['title_en']=='Reconstruction from Milnor K-theory modulo the characteristic'
    for row in item['source_files']:
        p=ROOT/'original/0015'/row['path'][len(item['source_dir'])+1:];data=p.read_bytes()
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['sha']
    translated=sorted(str(p.relative_to(DST)) for p in DST.rglob('*.tex'));assert len(translated)==11
    assert (DST/'LICENSE').read_bytes()==(ROOT/'source_catalog/LICENSE').read_bytes()
    retained=read(QA/'progress_version_at_start.json');assert retained['version_id']=='11'
    progress_output=OUT/'OpenAI_math_全库翻译进度_721篇.json'
    saved=read(ROOT/'saved_deliverables.json');assert len(saved)==39
    old=[r for r in saved if r['local_path']==str(progress_output)];assert len(old)==1
    assert old[0]['library_file_id']==retained['library_file_id'] and old[0]['current_version_number']==11
    manifest=read(ROOT/'publication_manifest.json');prior=[p for p in manifest['papers'] if p['sequence']<=14]
    assert [p['sequence'] for p in prior]==list(range(1,15)) and sum(p['pages'] for p in prior)==1025
    assert sha(Path(manifest['combined']['path']))==manifest['combined']['sha256']
    assert records['combined']['pages']==1025+records['paper']['pages']
    progress=read(ROOT/'progress.json');assert progress['source_commit']==COMMIT and progress['finished_papers']==14 and progress['next_sequence']==15
    now=datetime.now(timezone.utc).isoformat()
    manifest.setdefault('previous_combined',[]).append(manifest['combined']);manifest['combined']=records['combined'];manifest['papers']=prior+[records['paper']]
    item.update({'status':'complete','title_zh':records['paper']['title_zh'],'original_pages':36,'translated_pages':records['paper']['pages'],'output_pdf':records['paper']['path'],'completed_tex_files':translated,'completed_bibliography_files':['references.tex'],'validation':{'compiled':True,'visual_review':True,'complete_document':True,'math_and_references_checked':True,'independent_proof_verification':False},'completed_utc':now,'library_file_id':records['paper']['library_file_id'],'library_url':records['paper']['library_url']})
    progress.update({'finished_papers':15,'active_batch':[],'next_sequence':16,'last_updated_utc':now,'state':'in_progress','remaining_current_catalog_papers':706,'completed_sequences':list(range(1,16)),'next_paper':nxt['title_en'],'total_translated_pdf_pages':records['combined']['pages'],'combined_pdf':records['combined']})
    assert sum(p['status']=='complete' for p in cat)==15
    assert progress['total_translated_pdf_pages']==sum(p['pages'] for p in manifest['papers'])
    completion['publication_status']='Complete full translation, all proofs and references, formula checks, independent source-to-translation review, compilation and complete-page visual review; no independent verification of the original proof.'
    status={'sequence':15,'state':'complete','files':{f:'complete' for f in translated},'completed_utc':now,'pdf_sha256':records['paper']['sha256'],'translated_pages':records['paper']['pages'],'note':'All eight sections, all 33 proof environments and all arguments outside them, 15 references, one appendix title and two collected-volume titles translated and reviewed.'}
    write(ROOT/'publication_manifest.json',manifest);write(ROOT/'source_catalog/catalog.json',cat);write(ROOT/'progress.json',progress)
    write(QA/'translation_completion.json',completion);write(QA/'translation_status.json',status)
    public=dict(progress);public['状态说明']={'complete':'全文翻译、公式与引用检查、PDF编译和排版检查已完成','translation_in_progress':'翻译进行中，尚未满足全文交付条件','source_downloaded_pending_translation':'原文已备齐，尚未翻译','pending':'待翻译'}
    keys=['sequence','family_id','family_title','title_en','source_dir','pdf_path','status','source_commit','title_zh','original_pages','translated_pages','library_file_id','library_url']
    public['papers']=[{k:p[k] for k in keys if k in p} for p in cat];public['deliverables']=manifest;write(progress_output,public)
    readme=f'''OpenAI math 第015篇中文全译：阅读与编译说明

论文：由模ℓ Milnor K理论重构函数域
原题：Reconstruction of Function Fields from Mod-ℓ Milnor K-Theory
作者：OpenAI
原稿日期：2026年10月5日；中文翻译与排版日期：2026年11月16日。
原稿36页；中文全译{records['paper']['pages']}页。
来源：https://github.com/openai/math/tree/{COMMIT}/{item['source_dir']}
固定提交：{COMMIT}
许可：Apache License 2.0，全文见LICENSE；每个译文文件均标注修改声明。

一、完整性与核查范围
全文含8节正文、21个小节、33个proof环境中的完整证明及全部环境外论证。
正文1855个数学片段逐项核对；{formula['formula_count']}条完整公式中的{formula['condition_count']}处自然语言改动有明确源译映射。
公共检查器保持原样；严格检查只允许逐项记录的文字翻译与空白规范化，核对整个数学式本体。
全部68个原文标签及其引用、环境数量均保留；无缺失字符、溢出版心或未解析引用警告。
原稿无独立图环境或外部图片，3个数学array环境及其全部数学数据保留。
15条参考文献保留原题、作者、出版信息及URL，并附15个作品中文题名、1个附录中文题名及2个文集中文题名；15条均在正文引用。
双语题名重复6个数学片段，未删除任何原题中的数学记号，条目顺序和数字编号均保持原样。
12个原始文件与固定目录的Git blob标识精确吻合；原文副本保持原语言。
译文经过独立交叉审校、四轮XeLaTeX编译和每一页的实际视觉检查。
译稿保留原稿的数学结论和论证表述；翻译、转录与排版核查不构成对原稿数学结论的独立验证。

二、文件结构
translated/0015/：11个中文TeX文件（入口main.tex，含额外译者说明）及许可证。
originals/：原始README、10个TeX及原始PDF，共12个文件。
output/：本篇中文全译PDF。
qa/0015/：完整性、公式、引用、独立语义审校和逐页视觉核查记录。
source_catalog/：721篇稿件、373个结果族的固定目录；历史与撤回版本单独记录。
progress.json及publication_manifest.json：累计进度、已交付文件信息与下一篇位置。

三、编译
采用ctexart默认字体、11pt、A4、20毫米页边距。
使用包含ctex、xeCJK、Fandol及文中标准宏包的TeX Live。
在translated/0015目录连续运行四次：
  xelatex -interaction=nonstopmode -halt-on-error main.tex
或在本包根目录运行：python3 build_translations.py 0015
参考文献直接写于references.tex，无需BibTeX。

四、续译
已完成第001至015篇，15/721篇；尚余706篇；合订本累计{records['combined']['pages']}页。
下一篇第016篇：{nxt['title_en']}
中文题名：由模特征的Milnor K理论重构。
原稿路径：{nxt['pdf_path']}
仅当全文、全部证明与文献、公式引用、编译、独立对照和排版检查均完成时才标记complete。
'''
    readme_path=ROOT/'README_第015篇_阅读与编译说明.txt';readme_path.write_text(readme)
    entries={}
    def add(p,arc=None):
        assert p.is_file(),p
        name=arc or str(p.relative_to(ROOT));assert name not in entries;entries[name]=p
    for f in translated:add(DST/f)
    add(DST/'LICENSE')
    for row in item['source_files']:add(ROOT/'original/0015'/row['path'][len(item['source_dir'])+1:],'originals/'+row['path'])
    for name in ['LICENSE','catalog.json','snapshot.json','CONTENTS.md','README.md','history.md','extra_pdfs.json','preprints_tree_nosizes.json']:add(ROOT/'source_catalog'/name)
    add(ROOT/'source_catalog/LICENSE','LICENSE')
    for name in ['progress.json','publication_manifest.json','build_translations.py','render_qa.py','scripts/check_translation.py','translate_0015_root.py','translate_0015_references.py','fix_0015_layout.py','prepare_0015_audit.py','collect_0015_formula_mappings.py','render_0015_complete.py','finalize_0015_pdfs.py','complete_0015_visual.py','complete_0015_package.py']:add(ROOT/name)
    add(readme_path,'README_阅读与编译说明.txt');add(Path(records['paper']['path']),'output/'+records['paper']['filename'])
    for p in sorted((QA/'source_parts').rglob('*.tex')):add(p)
    exclude={'archive_contents.json','package_verification.json','prepared_publication_records.json','progress_version_at_start.json','root_review_baseline.json','english_scan_candidates.json','prebuild_structure_check.json','check_root_preliminary.json'}
    for p in sorted(QA.glob('*.json')):
        if p.name not in exclude and not any(s in p.stem for s in ['partial','draft','baseline','_raw']):add(p)
    assert sum(n.startswith('translated/0015/') and n.endswith('.tex') for n in entries)==11
    assert sum(n.startswith('originals/') for n in entries)==12
    archive=OUT/'OpenAI_math_第015篇_译稿与续译清单.zip'
    write(QA/'archive_contents.json',{'filename':archive.name,'completed_sequence':15,'full_translated_tex_files':11,'original_files':12,'files':[{'path':n,'size_bytes':p.stat().st_size,'sha256':sha(p)} for n,p in sorted(entries.items())],'note':'Own checksum omitted. Source copies are verbatim original text; drafts, page PNGs, compilation caches and runtime files excluded.'});add(QA/'archive_contents.json')
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for name,p in sorted(entries.items()):z.write(p,name)
    with zipfile.ZipFile(archive) as z:assert z.testzip() is None and len(z.namelist())==len(entries)
    write(QA/'package_verification.json',{'filename':archive.name,'files':len(entries),'bytes':archive.stat().st_size,'sha256':sha(archive),'zip_crc_check':'pass','translated_tex_files':11,'source_files_verified_against_git_blob_ids':12})
    write(ROOT/'upload_0015_sources_request.json',{'uploads':[{'local_path':str(archive),'purpose':'create_library_file','library_artifact_type':'other'},{'local_path':str(progress_output),'purpose':'replace_library_file','library_file_id':retained['library_file_id'],'expected_current_version':11,'version_reason':'完成第015篇全文，累计15/721篇，下一篇016；更新单篇和合订本。'}]})
    print(json.dumps({'completed':15,'remaining':706,'next':16,'pages':records['combined']['pages'],'archive_files':len(entries),'archive_bytes':archive.stat().st_size},ensure_ascii=False))
if __name__=='__main__':main()

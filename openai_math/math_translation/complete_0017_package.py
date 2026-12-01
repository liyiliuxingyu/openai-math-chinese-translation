#!/usr/bin/env python3
"""Package manuscript 017 after full QA and successful saves of both PDFs."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib, json, zipfile

ROOT=Path(__file__).resolve().parent;OUT=ROOT.parent/'output';QA=ROOT/'qa/0017';DST=ROOT/'translated/0017'
COMMIT='4eaee87548250b2682affda7d05d947c05554bae'
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    validation=read(QA/'final_validation.json');visual=validation['visual_review'];formula=read(QA/'all_math_text_translations.json')
    assert validation['sequence']==17 and validation['source_commit']==COMMIT and validation['source_original_pdf_pages']==26
    assert validation['main_sections']==7 and validation['subsections']==11 and validation['proof_environments']==24
    assert validation['source_tex_files']==8 and validation['translated_tex_files']==9 and validation['translated_bib_files']==1
    assert validation['body_math_fragments']==1190 and validation['source_labels']==47
    assert validation['all_anchors_and_environment_counts_equal'] and validation['all_body_mathematics_equal_after_documented_text_translation']
    assert validation['combined_page_text_exactly_matches_source_pdfs'] and validation['combined_link_targets_valid']
    assert not validation['errors_undefined_references_missing_glyphs_overfull_warnings']
    assert isinstance(visual,dict) and visual['result']=='pass' and not visual['unresolved_issues']
    assert visual['pages_actually_viewed']==list(range(1,validation['standalone']['pages']+1))
    assert formula['result']=='pass' and formula['all_mathematical_bodies_equal_after_only_documented_text_translations_and_whitespace_normalization']
    rendered=read(QA/'rendered_bibliography_math_audit.json')
    assert rendered['result']=='pass' and rendered['rendered_entries_audited']==20 and rendered['pdf_sha256']==sha(DST/'paper.pdf')
    semantic=read(QA/'semantic_review_index.json');assert semantic['result']=='pass' and semantic['all_translated_content_independently_reviewed']
    for row in semantic['files']:assert row['translation_sha256']==sha(DST/row['file'])
    for row in semantic['reports']:assert row['sha256']==sha(QA/row['file'])
    assert read(QA/'final_english_review.json')['result']=='pass'
    assert read(QA/'native_figure_check.json')['geometry_and_math_labels_exactly_preserved']
    completion=read(QA/'translation_completion.json')
    assert completion['source_proof_environments']==24 and completion['all_sections_full_translation'] and completion['all_proofs_included']
    records=read(QA/'prepared_publication_records.json');receipts=read(ROOT/'library_0017_pdf_receipts.json')['results']
    assert len(receipts)==2 and all(row['status']=='succeeded' and row['local_metadata_applied'] for row in receipts)
    for record in records.values():
        assert sha(Path(record['path']))==record['sha256']
        matches=[row for row in receipts if row['local_path']==record['path']];assert len(matches)==1
        record['library_file_id']=matches[0]['library_file_id'];record['library_url']='https://chatgpt.com/library?file_id='+matches[0]['library_file_id']+'&account_id=personal'
    assert records['paper']['sha256']==sha(DST/'paper.pdf')==visual['pdf_sha256']
    catalog=read(ROOT/'source_catalog/catalog.json');assert len(catalog)==721
    item=next(p for p in catalog if p['sequence']==17);next_item=next(p for p in catalog if p['sequence']==18)
    assert item['title_en']=='The Bogomolov-Pop reconstruction theorem' and len(item['source_files'])==11
    assert next_item['title_en']=='Unrestricted pro-modularity at the prime two'
    for row in item['source_files']:
        data=(ROOT/'original/0017'/row['path'][len(item['source_dir'])+1:]).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['sha']
    translated=sorted(str(p.relative_to(DST)) for p in DST.rglob('*') if p.suffix in {'.tex','.bib'})
    assert len(translated)==10 and len([name for name in translated if name.endswith('.tex')])==9
    assert (DST/'LICENSE').read_bytes()==(ROOT/'source_catalog/LICENSE').read_bytes()
    retained=read(QA/'progress_version_at_start.json');assert retained['version_id']=='13'
    progress_output=OUT/'OpenAI_math_全库翻译进度_721篇.json'
    saved=read(ROOT/'saved_deliverables.json');assert len(saved)==45
    old=[row for row in saved if row['local_path']==str(progress_output)];assert len(old)==1
    assert old[0]['library_file_id']==retained['library_file_id'] and old[0]['current_version_number']==13
    manifest=read(ROOT/'publication_manifest.json');prior=[p for p in manifest['papers'] if p['sequence']<=16]
    assert [p['sequence'] for p in prior]==list(range(1,17)) and sum(p['pages'] for p in prior)==1067
    assert sha(Path(manifest['combined']['path']))==manifest['combined']['sha256']
    assert records['combined']['pages']==1067+records['paper']['pages']
    progress=read(ROOT/'progress.json');assert progress['source_commit']==COMMIT and progress['finished_papers']==16 and progress['next_sequence']==17
    now=datetime.now(timezone.utc).isoformat()
    manifest.setdefault('previous_combined',[]).append(manifest['combined']);manifest['combined']=records['combined'];manifest['papers']=prior+[records['paper']]
    item.update({'status':'complete','title_zh':records['paper']['title_zh'],'original_pages':26,'translated_pages':records['paper']['pages'],'output_pdf':records['paper']['path'],'completed_tex_files':[f for f in translated if f.endswith('.tex')],'completed_bibliography_files':['references.bib'],'validation':{'compiled':True,'visual_review':True,'complete_document':True,'math_and_references_checked':True,'independent_proof_verification':False},'completed_utc':now,'library_file_id':records['paper']['library_file_id'],'library_url':records['paper']['library_url']})
    progress.update({'finished_papers':17,'active_batch':[],'next_sequence':18,'last_updated_utc':now,'state':'in_progress','remaining_current_catalog_papers':704,'completed_sequences':list(range(1,18)),'next_paper':next_item['title_en'],'total_translated_pdf_pages':records['combined']['pages'],'combined_pdf':records['combined']})
    assert sum(p['status']=='complete' for p in catalog)==17
    assert progress['total_translated_pdf_pages']==sum(p['pages'] for p in manifest['papers'])
    completion['publication_status']='Complete full translation, all proofs and references, formula checks, independent source-to-translation review, compilation and complete-page visual review; no independent verification of the original proof.'
    status={'sequence':17,'state':'complete','files':{f:'complete' for f in translated},'completed_utc':now,'pdf_sha256':records['paper']['sha256'],'translated_pages':records['paper']['pages'],'note':'Seven sections, twenty-four proof environments and all arguments outside them, twenty work titles, five collected-volume titles, one appendix title and eleven notes translated. Two source-native editable commutative diagrams preserved and figure caption translated.'}
    write(ROOT/'publication_manifest.json',manifest);write(ROOT/'source_catalog/catalog.json',catalog);write(ROOT/'progress.json',progress)
    write(QA/'translation_completion.json',completion);write(QA/'translation_status.json',status)
    public=dict(progress);public['状态说明']={'complete':'全文翻译、公式与引用检查、PDF编译和排版检查已完成','translation_in_progress':'翻译进行中，尚未满足全文交付条件','source_downloaded_pending_translation':'原文已备齐，尚未翻译','pending':'待翻译'}
    keys=['sequence','family_id','family_title','title_en','source_dir','pdf_path','status','source_commit','title_zh','original_pages','translated_pages','library_file_id','library_url']
    public['papers']=[{key:p[key] for key in keys if key in p} for p in catalog];public['deliverables']=manifest;write(progress_output,public)
    readme=f'''OpenAI math 第017篇中文全译：阅读与编译说明

论文：Bogomolov–Pop 重构定理
原题：The Bogomolov-Pop reconstruction theorem
作者：OpenAI
原稿日期：2026年9月23日；中文翻译与排版日期：2026年11月16日。
原稿26页；中文全译{records['paper']['pages']}页。
来源：https://github.com/openai/math/tree/{COMMIT}/{item['source_dir']}
固定提交：{COMMIT}
许可：Apache License 2.0，全文见LICENSE；每个译文文件均标注修改声明。

一、完整性与核查范围
完整翻译7节正文、11个小节、24个proof环境中的完整证明及全部环境外论证。
8个原始TeX文件中的1190个数学片段完整核对；{formula['formula_count']}条完整公式中的{formula['condition_count']}处自然语言翻译均有精确可逆的原译映射。
公共检查器保持原样；严格检查仅允许明确记录的文字翻译和空白规范化。
全部47个原文标签及其引用保留；普通标签与cleveref标签的编号逐一一致。
20条参考文献保留原题、作者、出版信息与URL，附20个工作中文题名、5个文集中文题名和11个说明字段译文（包括1个附录题名）。
20条文献均在正文引用；BibTeX的alpha引文标签与条目顺序和原文生成结果相同。
双语题名中的数学片段逐项核对，未删除原题中的任何数学记号。
原稿两幅tikzcd交换图（一幅位于figure环境，另一幅位于公式）保持可编辑，全部数学标签和箭头几何代码逐字节保留，图题完整翻译。
11个原始文件均与固定目录的Git blob标识吻合；原文副本保持原语言。
译文经过独立逐句交叉审校、四轮XeLaTeX和一轮BibTeX编译，并实际检查中文PDF的每一页。
最终无编译错误、未解析引用、缺失字符或溢出版心警告。
译稿保留原稿的数学结论与论证表述。翻译、转录与排版核查不构成对原稿数学结论的独立验证。

二、文件结构
translated/0017/：9个中文TeX文件（入口paper.tex，含额外译者说明）、1个双语BibTeX文件及许可证。
originals/：原始README、8个TeX、1个BibTeX和原始PDF，共11个文件。
output/：本篇中文全译PDF。
qa/0017/：完整性、数学、引用、独立语义审校及逐页视觉核查记录。
source_catalog/：721篇稿件、373个结果族的固定目录；历史和撤回版本另行记录。
progress.json和publication_manifest.json：累计进度、交付文件和下一篇位置。

三、编译
采用ctexart默认字体、11pt、A4、20毫米页边距。
使用包含ctex、xeCJK、Fandol、tikz-cd、cleveref及文中标准宏包的TeX Live。
在translated/0017目录依次执行：
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
  bibtex paper
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
或在本包根目录运行：python3 build_translations.py 0017
入口文件内保留ctex与当前LaTeX cleveref标签钩子的兼容设置；该设置不更改数学或编号。
另有局部数学重音兼容设置，使平展上同调记号中的重音正确显示；正文公式写法保持原样。

四、续译
已完成第001至017篇，17/721篇；尚余704篇；合订本累计{records['combined']['pages']}页。
下一篇第018篇：{next_item['title_en']}
原稿路径：{next_item['pdf_path']}
仅当全文、全部证明和文献、公式引用、编译、独立对照及排版检查均完成时才标记complete。
'''
    readme_path=ROOT/'README_第017篇_阅读与编译说明.txt';readme_path.write_text(readme)
    entries={}
    def add(path,arc=None):
        assert path.is_file(),path
        name=arc or str(path.relative_to(ROOT));assert name not in entries;entries[name]=path
    for name in translated:add(DST/name)
    add(DST/'LICENSE')
    for row in item['source_files']:add(ROOT/'original/0017'/row['path'][len(item['source_dir'])+1:],'originals/'+row['path'])
    for name in ['LICENSE','catalog.json','snapshot.json','CONTENTS.md','README.md','history.md','extra_pdfs.json','preprints_tree_nosizes.json']:add(ROOT/'source_catalog'/name)
    add(ROOT/'source_catalog/LICENSE','LICENSE')
    for name in ['progress.json','publication_manifest.json','build_translations.py','render_qa.py','scripts/check_translation.py','translate_0017_references.py','scripts/check_0017_bibliography.py','prepare_0017_audit.py','collect_0017_formula_mappings.py','render_0017_complete.py','finalize_0017_pdfs.py','complete_0017_visual.py','complete_0017_package.py']:add(ROOT/name)
    add(readme_path,'README_阅读与编译说明.txt');add(Path(records['paper']['path']),'output/'+records['paper']['filename'])
    for path in sorted((QA/'source_parts').rglob('*')):
        if path.suffix in {'.tex','.bib'}:add(path)
    exclude={'archive_contents.json','package_verification.json','prepared_publication_records.json','progress_version_at_start.json','english_scan_candidates.json','prebuild_structure_check.json','check_root_preliminary.json'}
    for path in sorted(QA.glob('*.json')):
        if path.name not in exclude and not any(term in path.stem for term in ['partial','draft','baseline','_raw']):add(path)
    assert sum(name.startswith('translated/0017/') and name.endswith('.tex') for name in entries)==9
    assert sum(name.startswith('translated/0017/') and name.endswith('.bib') for name in entries)==1
    assert sum(name.startswith('originals/') for name in entries)==11
    archive=OUT/'OpenAI_math_第017篇_译稿与续译清单.zip'
    write(QA/'archive_contents.json',{'filename':archive.name,'completed_sequence':17,'full_translated_tex_files':9,'full_translated_bib_files':1,'original_files':11,'files':[{'path':name,'size_bytes':path.stat().st_size,'sha256':sha(path)} for name,path in sorted(entries.items())],'note':'Own checksum omitted. Source copies are verbatim original text; drafts, page PNGs, compilation caches and runtime files excluded.'});add(QA/'archive_contents.json')
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for name,path in sorted(entries.items()):z.write(path,name)
    with zipfile.ZipFile(archive) as z:assert z.testzip() is None and len(z.namelist())==len(entries)
    write(QA/'package_verification.json',{'filename':archive.name,'files':len(entries),'bytes':archive.stat().st_size,'sha256':sha(archive),'zip_crc_check':'pass','translated_tex_files':9,'translated_bib_files':1,'source_files_verified_against_git_blob_ids':11})
    write(ROOT/'upload_0017_sources_request.json',{'uploads':[{'local_path':str(archive),'purpose':'create_library_file','library_artifact_type':'other'},{'local_path':str(progress_output),'purpose':'replace_library_file','library_file_id':retained['library_file_id'],'expected_current_version':13,'version_reason':'完成第017篇全文，累计17/721篇，下一篇018；更新单篇和合订本。'}]})
    print(json.dumps({'completed':17,'remaining':704,'next':18,'pages':records['combined']['pages'],'archive_files':len(entries),'archive_bytes':archive.stat().st_size},ensure_ascii=False))

if __name__=='__main__':main()

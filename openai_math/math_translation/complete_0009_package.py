#!/usr/bin/env python3
"""Record the completed ninth translation and package its editable sources."""
from datetime import datetime,timezone
from pathlib import Path
import hashlib,json,zipfile
ROOT=Path(__file__).resolve().parent;OUT=ROOT.parent/'output';QA=ROOT/'qa/0009';TARGET=ROOT/'translated/0009'
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
validation=read(QA/'final_validation.json')
assert validation['visual_review']['result']=='pass'
assert not validation['errors_undefined_references_missing_glyphs_overfull_warnings']
rendered_bib=read(QA/'rendered_bibliography_math_audit.json')
assert rendered_bib['result']=='pass' and rendered_bib['all_rendered_entries_covered']
assert rendered_bib['bbl_sha256']==sha(TARGET/'paper.bbl')
assert rendered_bib['pdf_sha256']==sha(TARGET/'paper.pdf')
records=read(QA/'prepared_publication_records.json');receipts=read(ROOT/'library_0009_pdf_receipts.json')['results']
assert len(receipts)==2 and all(r['status']=='succeeded' and r['local_metadata_applied'] for r in receipts)
for record in records.values():
    assert sha(Path(record['path']))==record['sha256']
    receipt=next(r for r in receipts if r['local_path']==record['path'])
    record['library_file_id']=receipt['library_file_id']
    record['library_url']='https://chatgpt.com/library?file_id='+receipt['library_file_id']+'&account_id=personal'
manifest=read(ROOT/'publication_manifest.json');old_combined=manifest['combined']
manifest['papers']=[p for p in manifest['papers'] if p['sequence']!=9]+[records['paper']]
manifest['papers'].sort(key=lambda p:p['sequence']);manifest['combined']=records['combined']
if old_combined['filename']!=records['combined']['filename']:manifest.setdefault('previous_combined',[]).append(old_combined)
write(ROOT/'publication_manifest.json',manifest)
now=datetime.now(timezone.utc).isoformat();catalog=read(ROOT/'source_catalog/catalog.json')
item=next(p for p in catalog if p['sequence']==9)
translated_files=sorted(str(p.relative_to(TARGET)) for p in TARGET.rglob('*') if p.suffix in {'.tex','.bib'})
assert len(translated_files)==13
item.update({'status':'complete','title_zh':records['paper']['title_zh'],'translated_pages':records['paper']['pages'],'output_pdf':records['paper']['path'],'completed_tex_files':[f for f in translated_files if f.endswith('.tex')],'completed_bibliography_files':[f for f in translated_files if f.endswith('.bib')],'validation':{'compiled':True,'visual_review':True,'complete_document':True,'math_and_references_checked':True,'independent_proof_verification':False},'completed_utc':now,'library_file_id':records['paper']['library_file_id'],'library_url':records['paper']['library_url']})
write(ROOT/'source_catalog/catalog.json',catalog)
progress=read(ROOT/'progress.json');next_item=next(p for p in catalog if p['sequence']==10)
progress.update({'finished_papers':9,'active_batch':[],'next_sequence':10,'last_updated_utc':now,'state':'in_progress','remaining_current_catalog_papers':712,'completed_sequences':list(range(1,10)),'next_paper':next_item['title_en'],'total_translated_pdf_pages':records['combined']['pages'],'combined_pdf':records['combined']})
assert sum(p['status']=='complete' for p in catalog)==9
assert progress['total_translated_pdf_pages']==sum(p['pages'] for p in manifest['papers'])
write(ROOT/'progress.json',progress)
completion=read(QA/'translation_completion.json')
completion['publication_status']='Complete verified translation: all prose, proofs, bibliography, mathematical transcription, compilation and complete-page visual review passed.'
write(QA/'translation_completion.json',completion)
status=read(QA/'translation_status.json')
status.update({'state':'complete','files':{f:'complete' for f in translated_files},'note':'Full manuscript: all nine main sections, all proofs, one editable native LaTeX figure and all 51 bibliography database entries translated; transcription, compilation and complete-page visual review passed. This is not independent proof verification.','completed_utc':now,'pdf_sha256':records['paper']['sha256'],'translated_pages':records['paper']['pages']})
write(QA/'translation_status.json',status)
published=dict(progress)
published['状态说明']={'complete':'全文翻译、公式与引用检查、PDF编译和排版检查已完成','translation_in_progress':'翻译进行中，尚未满足全文交付条件','source_downloaded_pending_translation':'原文已备齐，尚未翻译','pending':'待翻译'}
public_keys=['sequence','family_id','family_title','title_en','source_dir','pdf_path','status','source_commit','title_zh','original_pages','translated_pages','library_file_id','library_url']
published['papers']=[{k:p[k] for k in public_keys if k in p} for p in catalog];published['deliverables']=manifest
progress_output=OUT/'OpenAI_math_全库翻译进度_721篇.json';write(progress_output,published)
source_checks=[]
for f in item['source_files']:
    p=ROOT/'originals'/f['path'];data=p.read_bytes();git_sha=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    assert git_sha==f['sha'],f['path'];source_checks.append({'path':f['path'],'git_blob_sha1':git_sha,'sha256':sha(p)})
assert len(source_checks)==14
write(QA/'source_integrity.json',{'source_commit':progress['source_commit'],'all_14_original_files_match_catalog_git_blob_ids':True,'files':source_checks})
readme=f'''OpenAI math 第009篇中文全译：阅读与编译说明

论文：具有有理二挠点的椭圆曲线的逐点2-逆命题
原题：A pointwise 2-converse for elliptic curves with rational two-torsion
作者：OpenAI
原稿日期：2026年10月7日
中文翻译与排版日期：2026年11月14日
原文 PDF：91 页；中文 PDF：{records['paper']['pages']} 页。
来源：https://github.com/openai/math/tree/{progress['source_commit']}/{item['source_dir']}
固定提交：{progress['source_commit']}
许可证：Apache License 2.0（见 LICENSE）。全部译文 TeX 和 BibTeX 文件均标注修改声明。

一、完整性
本篇包含原文全部9节正文、所有定理/命题/引理/推论及其完整证明，以及1幅可编辑LaTeX证明路线图。
参考文献数据库的51条条目均附中文题名；正文实际引用并列入参考文献表的条目为{validation['references']['cited_entries']}条。
作者、原题、出版信息和链接均保留；5个论文集题名也附中文译名。
文中数学主张依原作者表述呈现；翻译、公式与排版核验不构成对原证明正确性的独立验证。
正文、图示和摘要共有{validation['body_math_fragments']}个数学片段，均完成规范化转写对照。
其中2条公式内的3处纯文字条件翻译为中文（squarefree两处、fundamental一处），完整对应已单独记录；
原始检查器保留这项预期差异，仅应用所记录的文字映射后，其余数学内容全部对应一致。
双语参考文献额外重复{validation['references']['math_fragments_duplicated_in_bilingual_titles']}个题名内数学片段，无原文片段缺失。
原文模块化TeX布局原样保存，原始14个文件均与固定目录的Git blob标识匹配。
路线图用原生LaTeX表格、文本框和数学箭头绘制，尺寸和结构保留，文字与图注完整译出。
公式编号、参考文献键、引用目标、URL及环境数量经过检查，参考文献排序与原文一致。
中文题名均设置大小写保护，实际排版的全部参考文献已逐项核对数学记号。
全部译文经过独立交叉审校，PDF完成四轮XeLaTeX及一次BibTeX最终编译，并逐页视觉审校。

二、文件
output/：本篇完整中文PDF。
translated/0009/：可编辑中文LaTeX源文件；入口paper.tex；translation_note.tex为译本说明。
translated/0009/references.bib：完整双语参考文献数据库。
originals/：来自固定提交、经Git blob校验的原始README、TeX、BibTeX和PDF。
qa/0009/source_parts/：用于逐项核验的原始build目录副本，保留英文原文。
qa/0009/：公式、引用、术语、翻译交叉审校及排版核验记录。
source_catalog/：721篇当前稿件与373个结果族的固定目录快照；历史及撤回版本另行记录。
progress.json / publication_manifest.json：累计进度及已经交付的文件信息。

三、编译
使用支持中文的TeX Live及XeLaTeX，需ctex、xeCJK、Fandol及源文件列出的标准宏包。
文档采用ctexart默认字体设置、11pt、A4和20mm页边距，不自定义字体。
在translated/0009目录依次运行：
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
  bibtex paper
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
  xelatex -interaction=nonstopmode -halt-on-error paper.tex
也可在本包根目录运行：python3 build_translations.py 0009

四、续译位置
已完成：第001至009篇，共9/721篇，累计{records['combined']['pages']}页；余712篇。
下一篇：第010篇 {next_item['title_en']}
中文题名：Catalan 常数是无理数
路径：{next_item['pdf_path']}
只有全文、所有证明、参考文献、公式/引用核查、编译和排版审校全部完成后，才能将稿件标记为complete。
'''
readme_path=ROOT/'README_第009篇_阅读与编译说明.txt';readme_path.write_text(readme)
entries={}
def add(p,arc=None):
    assert p.is_file(),p
    n=arc or str(p.relative_to(ROOT));assert n not in entries,n;entries[n]=p
for p in sorted(TARGET.rglob('*')):
    if p.suffix in {'.tex','.bib'}:add(p)
add(TARGET/'LICENSE')
for p in sorted((ROOT/'originals'/item['source_dir']).rglob('*')):
    if p.is_file():add(p)
for n in ['LICENSE','catalog.json','snapshot.json','CONTENTS.md','README.md','history.md','extra_pdfs.json','preprints_tree_nosizes.json']:add(ROOT/'source_catalog'/n)
add(ROOT/'source_catalog/LICENSE','LICENSE')
for n in ['progress.json','publication_manifest.json','build_translations.py','render_qa.py','scripts/check_translation.py','scripts/check_0009_bibliography.py','qa/terminology.json','translate_0009_references.py','finalize_0009_pdfs.py','complete_0009_package.py']:add(ROOT/n)
for n in ['bibliography_order_original/original.bbl','bibliography_order_original/original.blg']:add(QA/n)
add(readme_path,'README_阅读与编译说明.txt');add(Path(records['paper']['path']),'output/'+records['paper']['filename'])
for p in sorted((QA/'source_parts').rglob('*')):
    if p.is_file():add(p)
exclude={'archive_contents.json','package_verification.json','prepared_publication_records.json','semantic_review_root_partial.json','root_initial_math_check.json','root_partial_check.json','check_b_coefficients.json'}
for p in sorted(QA.rglob('*')):
    if p.is_file() and p.suffix in {'.json','.txt'} and p.name not in exclude and 'source_parts' not in p.parts:add(p)
contents={'filename':'OpenAI_math_第009篇_译稿与续译清单.zip','completed_sequence':9,'full_translated_tex_files':12,'full_translated_bib_files':1,'original_files':len(source_checks),'files':[{'path':n,'size_bytes':p.stat().st_size,'sha256':sha(p)} for n,p in sorted(entries.items())],'note':'This index omits its own checksum. Audit source parts retain the original language verbatim. Incomplete translations, temporary drafts, compilation caches and platform runtimes are excluded.'}
assert sum(n.startswith('translated/0009/') and n.endswith('.tex') for n in entries)==12
assert sum(n.startswith('translated/0009/') and n.endswith('.bib') for n in entries)==1
write(QA/'archive_contents.json',contents);add(QA/'archive_contents.json')
archive=OUT/contents['filename']
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    for n,p in sorted(entries.items()):z.write(p,n)
with zipfile.ZipFile(archive) as z:assert z.testzip() is None and len(z.namelist())==len(entries)
write(QA/'package_verification.json',{'filename':archive.name,'files':len(entries),'bytes':archive.stat().st_size,'sha256':sha(archive),'zip_crc_check':'pass','translated_tex_files':12,'translated_bib_files':1,'source_files_verified_against_git_blob_ids':len(source_checks)})
old_progress=next(r for r in read(ROOT/'saved_deliverables.json') if r['local_path']==str(progress_output))
assert old_progress['current_version_number']==5
request={'uploads':[{'local_path':str(archive),'purpose':'create_library_file','library_artifact_type':'other'},{'local_path':str(progress_output),'purpose':'replace_library_file','library_file_id':old_progress['library_file_id'],'expected_current_version':5,'version_reason':'完成第009篇全文，累计9/721篇，下一篇010，更新单篇PDF和第001至009篇合订本信息。'}]}
write(ROOT/'upload_0009_sources_request.json',request)
print(json.dumps({'completed':progress['completed_sequences'],'remaining':712,'next':10,'total_pages':records['combined']['pages'],'archive':str(archive),'archive_files':len(entries),'archive_bytes':archive.stat().st_size,'source_integrity':'14/14 matched Git blob IDs'},ensure_ascii=False,indent=2))

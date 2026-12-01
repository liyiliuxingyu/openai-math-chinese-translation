#!/usr/bin/env python3
"""Recover the active translation project from saved, CRC-checked release packages."""
from pathlib import Path
import hashlib, json, re, shutil

ROOT=Path(__file__).resolve().parent
PACKAGES=ROOT/'recovery_packages'
DEST=ROOT/'handoff_project'
PROJECT=DEST/'math_translation'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
catalog=json.loads((PACKAGES/'0018/source_catalog/catalog.json').read_text())
source_dirs={p['source_dir']:p['sequence'] for p in catalog}
rows=[];changes=[];excluded=[]
ordered=['0001_0003']+[f'{n:04d}' for n in range(4,19)]
for key in ordered:
    base=PACKAGES/key
    for p in sorted(base.rglob('*')):
        if not p.is_file():continue
        rel=p.relative_to(base)
        if rel.parts[0]=='output':
            if not re.match(r'^\d{3}_',p.name):
                excluded.append({'package':key,'path':str(rel),'reason':'Superseded cumulative PDF; latest 001–018 cumulative PDF is retained.'});continue
            target=DEST/rel
        elif rel.parts[0]=='originals':
            repo_path='/'.join(rel.parts[1:]);matches=[(d,n) for d,n in source_dirs.items() if repo_path.startswith(d+'/')]
            assert len(matches)==1,repo_path
            directory,sequence=matches[0]
            target=PROJECT/'original'/f'{sequence:04d}'/repo_path[len(directory)+1:]
        elif p.name=='README_阅读与编译说明.txt':target=PROJECT/'readme'/f'{key}_阅读与编译说明.txt'
        elif p.name=='OpenAI_math_全库翻译进度_721篇.json':
            excluded.append({'package':key,'path':str(rel),'reason':'Superseded progress snapshot; authoritative version 15 is retained.'});continue
        elif p.name=='SOURCE_FILES_SHA256.json':target=DEST/'recovery_evidence'/f'{key}_SOURCE_FILES_SHA256.json'
        else:target=PROJECT/rel
        if target.exists():
            if sha(target)==sha(p):
                rows.append({'package':key,'source':str(rel),'target':str(target.relative_to(DEST)),'sha256':sha(p),'action':'identical_deduplication'});continue
            if rel.suffix=='.py':
                prev=next((r for r in reversed(rows) if r['target']==str(target.relative_to(DEST))),None)
                history=DEST/'historical'/'earlier_script_versions'/(prev['package'] if prev else 'unknown')/rel
                history.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(target,history)
            elif rel.parts[0] in {'translated','originals','qa'} and str(rel)!='qa/terminology.json':
                raise AssertionError(f'Conflicting content that needs human review: {key} {rel}')
            changes.append({'target':str(target.relative_to(DEST)),'old_sha256':sha(target),'new_sha256':sha(p),'selected_package':key})
        target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,target)
        rows.append({'package':key,'source':str(rel),'target':str(target.relative_to(DEST)),'sha256':sha(p),'action':'copied'})
for key in ['0010_partial_1_2','0010_partial_1_4']:
    for p in sorted((PACKAGES/key).rglob('*')):
        if not p.is_file():continue
        rel=p.relative_to(PACKAGES/key)
        if p.suffix in {'.log','.aux','.out','.toc','.pdf'}:
            excluded.append({'package':key,'path':str(rel),'reason':'Superseded partial PDF or reproducible compilation cache; final paper010 is retained.'});continue
        target=DEST/'historical'/'superseded_partial_0010'/key/rel
        target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,target)
for p in sorted((PACKAGES/'scope_audit').rglob('*')):
    if p.is_file():
        target=PROJECT/'scope_audit'/p.relative_to(PACKAGES/'scope_audit');target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,target)
shutil.copytree(PACKAGES/'0019_source',PROJECT/'original/0019',dirs_exist_ok=True)
for name in ['OpenAI_math_中文全译_第001至018篇_合订本.pdf','OpenAI_math_全库翻译进度_721篇.json']:
    target=DEST/'output'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(ROOT/'recovered_library'/name,target)
shutil.copy2(ROOT/'recovered_library/OpenAI_math_scope_check.json',PROJECT/'scope_audit/OpenAI_math_scope_check_current.json')
shutil.copy2(PROJECT/'LICENSE',DEST/'LICENSE')
for name in ['archive_inventory.json','extracted_packages.json','supplemental_source_fetch.json']:
    target=DEST/'recovery_evidence'/name;target.parent.mkdir(exist_ok=True);shutil.copy2(ROOT/'recovery_logs'/name,target)
originals=[]
for item in catalog[:19]:
    for row in item['source_files']:
        rel=row['path'][len(item['source_dir'])+1:];p=PROJECT/'original'/f"{item['sequence']:04d}"/rel;data=p.read_bytes()
        actual=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest();assert actual==row['sha'],p
        originals.append({'sequence':item['sequence'],'path':str(p.relative_to(DEST)),'git_blob_sha':actual,'sha256':sha(p)})
manifest=json.loads((PROJECT/'publication_manifest.json').read_text())
pdfs=[]
for row in manifest['papers']:
    p=DEST/'output'/row['filename'];assert sha(p)==row['sha256'],p
    pdfs.append({'sequence':row['sequence'],'path':str(p.relative_to(DEST)),'sha256':sha(p),'pages':row['pages']})
combined=DEST/'output'/manifest['combined']['filename'];assert sha(combined)==manifest['combined']['sha256']
write(DEST/'recovery_evidence/recovery_report.json',{'result':'pass','scope':'Recover current sources, original files, audits, scripts and final PDFs. This is a byte-level recovery check, not a new translation review.','source_commit':'4eaee87548250b2682affda7d05d947c05554bae','complete_papers':18,'next_paper':19,'next_source_prepared':True,'original_files_verified':len(originals),'completed_original_files_verified':sum(r['sequence']<=18 for r in originals),'next_original_files_verified':sum(r['sequence']==19 for r in originals),'originals':originals,'pdfs':pdfs,'combined':{'path':str(combined.relative_to(DEST)),'sha256':sha(combined),'pages':manifest['combined']['pages']},'copied_and_deduplicated_files':rows,'common_file_version_choices':changes,'excluded_redundant_files':excluded})
print(json.dumps({'result':'pass','recovered_papers':len(pdfs),'original_files':len(originals),'single_pdf_pages':sum(r['pages'] for r in pdfs),'next_source_prepared':True,'project':str(DEST)},ensure_ascii=False))

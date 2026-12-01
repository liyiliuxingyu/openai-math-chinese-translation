#!/usr/bin/env python3
"""Record verified successful receipts for all four manuscript 018 deliverables."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
ROOT=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    receipts=read(ROOT/'library_0018_pdf_receipts.json')['results']+read(ROOT/'library_0018_source_receipts.json')['results']
    assert len(receipts)==4 and all(row['status']=='succeeded' and row['local_metadata_applied'] for row in receipts)
    progress_rows=[row for row in receipts if row['purpose']=='replace_library_file'];assert len(progress_rows)==1
    retained=read(ROOT/'qa/0018/progress_version_at_start.json');assert retained['version_id']=='14'
    assert progress_rows[0]['library_file_id']==retained['library_file_id']
    assert progress_rows[0]['current_version_number']==15
    now=datetime.now(timezone.utc).isoformat();records=[]
    for receipt in receipts:
        path=Path(receipt['local_path']);assert path.is_file()
        record=dict(receipt);record.update({'filename':path.name,'size_bytes':path.stat().st_size,'sha256':sha(path),'saved_utc':now,'library_url':'https://chatgpt.com/library?file_id='+receipt['library_file_id']+'&account_id=personal'});records.append(record)
    validation=read(ROOT/'qa/0018/final_validation.json');assert validation['visual_review']['result']=='pass'
    for key in ['standalone','combined']:
        artifact=validation[key];record=next(row for row in records if row['local_path']==artifact['path']);assert record['sha256']==artifact['sha256']
    package=read(ROOT/'qa/0018/package_verification.json');assert next(row for row in records if row['filename']==package['filename'])['sha256']==package['sha256']
    saved=read(ROOT/'saved_deliverables.json');assert len(saved)==48
    new_paths={row['local_path'] for row in records};saved=[row for row in saved if row['local_path'] not in new_paths]+records;assert len(saved)==51
    progress=read(ROOT/'progress.json');assert progress['finished_papers']==18 and progress['next_sequence']==19
    assert validation['sequence']==18 and validation['source_original_pdf_pages']==29 and validation['standalone']['pages']==27
    assert progress['source_commit']=='4eaee87548250b2682affda7d05d947c05554bae'
    assert progress['total_translated_pdf_pages']==validation['combined']['pages']==1118
    assert progress['remaining_current_catalog_papers']==703 and progress['next_paper']=='The Dimension of the Two-Adic Hecke Algebra at Odd Level'
    assert progress['catalog_manuscripts']==721 and progress['result_families']==373
    assert package['filename']=='OpenAI_math_第018篇_译稿与续译清单.zip' and package['zip_crc_check']=='pass'
    progress_path=ROOT.parent/'output/OpenAI_math_全库翻译进度_721篇.json'
    assert progress_rows[0]['local_path']==str(progress_path)
    assert read(progress_path)['finished_papers']==18 and read(progress_path)['next_sequence']==19
    assert len({row['local_path'] for row in records})==4
    delivery={'sequence':18,'title_zh':'素数 2 处的无限制 pro-模性','completed_utc':now,'source_commit':progress['source_commit'],'original_pdf_pages':29,'translated_pdf_pages':validation['standalone']['pages'],'completed_sequences':list(range(1,19)),'catalog_manuscripts':721,'remaining_papers':703,'next_sequence':19,'next_title_en':progress['next_paper'],'next_title_zh':'奇数级 2 进 Hecke 代数的维数','total_translated_pdf_pages':validation['combined']['pages'],'all_four_artifacts_saved':True,'files':records,'validation':'qa/0018/final_validation.json','source_package_verification':'qa/0018/package_verification.json'}
    write(ROOT/'saved_deliverables.json',saved)
    write(ROOT/'delivery_0018.json',delivery)
    print(json.dumps({'all_four_artifacts_saved':True,'finished':18,'total':721,'remaining':703,'single_pages':validation['standalone']['pages'],'combined_pages':validation['combined']['pages'],'progress_version':15,'saved_deliverables':len(saved),'files':[{'filename':row['filename'],'size_bytes':row['size_bytes'],'sha256':row['sha256'],'library_url':row['library_url']} for row in records]},ensure_ascii=False,indent=2))

if __name__=='__main__':main()

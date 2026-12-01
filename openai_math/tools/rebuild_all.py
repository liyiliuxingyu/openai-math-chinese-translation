#!/usr/bin/env python3
"""Explicitly rebuild completed manuscripts into runtime; preserve all historical files."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import argparse, hashlib, json, subprocess, sys, time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', action='store_true', help='Confirm rebuilding all completed papers in isolated directories')
    parser.add_argument('--jobs', type=int, choices=range(1,5), default=2)
    args = parser.parse_args()
    if not args.run:
        parser.print_help()
        return 2
    try:
        import fitz
    except ImportError:
        parser.error('Install requirements-render.txt before the optional all-paper rebuild test.')
    ROOT=Path(__file__).resolve().parents[1]
    OUT=ROOT/'runtime/full_rebuild_test'
    OUT.mkdir(parents=True,exist_ok=True)
    manifest=json.loads((ROOT/'math_translation/publication_manifest.json').read_text())
    source_files=sorted(p for p in (ROOT/'math_translation/translated').rglob('*') if p.is_file())
    hashfile=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    before={str(p.relative_to(ROOT)):hashfile(p) for p in source_files}
    def one(row):
        n=row['sequence'];start=time.monotonic()
        run=subprocess.run([sys.executable,str(ROOT/'resume.py'),'build',f'{n:04d}','--json'],cwd=ROOT.parent,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,timeout=900)
        (OUT/f'{n:04d}.stdout.json').write_text(run.stdout)
        (OUT/f'{n:04d}.stderr.txt').write_text(run.stderr)
        try:payload=json.loads(run.stdout)
        except Exception:payload={'unparsed_stdout':run.stdout[-3000:]}
        reports=list((ROOT/'runtime/build'/f'{n:04d}').rglob('*.pdf'))
        rebuilt=[]
        for pdf in reports:
            with fitz.open(pdf) as doc:count=len(doc)
            rebuilt.append({'path':str(pdf.relative_to(ROOT)),'pages':count,'sha256':hashfile(pdf)})
        result={'sequence':n,'returncode':run.returncode,'elapsed_seconds':round(time.monotonic()-start,2),'report':payload,'rebuilt_pdfs':rebuilt,'expected_historical_pages':row['pages'],'historical_delivered_pdf_preserved':hashfile(ROOT/'output'/row['filename'])==row['sha256']}
        print(json.dumps({'finished':n,'returncode':run.returncode,'status':payload.get('result'),'pages':[r['pages'] for r in rebuilt]},ensure_ascii=False),flush=True)
        return result
    results=[]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending={pool.submit(one,row):row for row in manifest['papers']}
        for future in as_completed(pending):
            row=pending[future]
            try:results.append(future.result())
            except Exception as error:results.append({'sequence':row['sequence'],'returncode':-1,'error':repr(error)})
            (OUT/'interim_results.json').write_text(json.dumps(sorted(results,key=lambda r:r['sequence']),ensure_ascii=False,indent=2)+'\n')
    after={str(p.relative_to(ROOT)):hashfile(p) for p in source_files}
    assert before==after,'A preserved source file changed during isolated rebuilds'
    report={'checked_utc':datetime.now(timezone.utc).isoformat(),'scope':'Fresh isolated rebuild of every completed manuscript using the portable entry point; no new translation or visual/proof review.','source_files_unchanged':True,'source_file_count':len(before),'results':sorted(results,key=lambda r:r['sequence']),'successful_sequences':sorted(r['sequence'] for r in results if r['returncode']==0),'failed_sequences':sorted(r['sequence'] for r in results if r['returncode']!=0),'all_historical_pdfs_unchanged':all(r.get('historical_delivered_pdf_preserved') for r in results)}
    (OUT/'all_papers_rebuild_test.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['successful_sequences','failed_sequences','source_files_unchanged','all_historical_pdfs_unchanged']},ensure_ascii=False),flush=True)
    return 1 if report['failed_sequences'] else 0

if __name__ == '__main__':
    raise SystemExit(main())

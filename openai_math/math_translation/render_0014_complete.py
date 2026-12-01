#!/usr/bin/env python3
"""Render every final page and bind images to the exact compiled manuscript."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib, json
import fitz
from render_qa import render
ROOT=Path(__file__).resolve().parent
QA=ROOT/'qa/0014'
PDF=ROOT/'translated/0014/paper.pdf'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
original_sha=sha(PDF)
with fitz.open(PDF) as d:count=len(d)
render('0014',list(range(1,count+1)))
assert original_sha==sha(PDF)
report={'pdf_sha256':original_sha,'page_count':count,'render_scale':1.4,
        'rendered_utc':datetime.now(timezone.utc).isoformat(),
        'pages':[{'page':n,'png_sha256':sha(QA/f'page_{n}.png')} for n in range(1,count+1)]}
(QA/'render_manifest.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'pdf_sha256':original_sha,'all_pages_rendered':count},ensure_ascii=False))

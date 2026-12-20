"""Bundle the canonical, versioned sources once. Do not include caches, transcripts or superseded combined PDFs."""
from pathlib import Path
import zipfile, hashlib, json, subprocess, sys
from resumepack import included, inspect
root=Path('paper_updates')
plan=json.loads((root/'progress.json').read_text(encoding='utf8'))
dest=Path(sys.argv[1] if len(sys.argv)>1 else 'runtime/release')
dest.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(root.resolve()))
import binding
ids=binding.numbering(plan)
last=ids[-1]
pdf=dest/(binding.stem(ids)+'.pdf')
report=json.loads(pdf.with_suffix('.json').read_text(encoding='utf8'))
binding.check_rows(plan,report)
def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
if not (report['pages']==plan['pages'] and report['sha256']==sha(pdf) and report['bookmarks_match']
        and report['page_text_size_link_rectangles_and_destinations_match']):
    raise ValueError('合订本复核失败')
archive=dest/f'resume-{last:03d}.zip'
commit=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
names=subprocess.check_output(['git','ls-files','-z','--','README.md','MAINTENANCE.md','.github','tools',
    'paper_updates','openai_math/lean_zh','openai_math/math_translation/translated',
    'openai_math/math_translation/qa','openai_math/math_translation/source_catalog',
    'openai_math/handoff_state.json','openai_math/README_接续说明.txt']).decode().split('\0')
names = sorted(n for n in names if n and included(n))
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    z.writestr('SOURCE_COMMIT.txt',commit+'\n')
    for n in names:
        if Path(n).is_symlink():raise ValueError(n)
        z.write(n,n)
inspect(archive, expected_commit=commit, expected_names=names)
assets=[archive,pdf,pdf.with_suffix('.json')]
(dest/'SHA256SUMS').write_text(''.join(f'{sha(p)}  {p.name}\n' for p in assets),encoding='utf8')
print(archive,archive.stat().st_size)

"""Run from checkout root. Compare reviewed sources, the newly built aux files and all formal references."""
from pathlib import Path
import hashlib, json, subprocess, sys, os, re
from tempfile import TemporaryDirectory
import shutil

ROOT = Path('paper_updates')
def read(path):
    return path.read_text(encoding='utf-8')
def run(*args, cwd=None):
    subprocess.run(args, cwd=cwd, check=True)
def indexes(path):
    data = read(path)
    return (dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}', data)),
            dict(re.findall(r'\\bibcite\{([^}]+)\}\{([^}]*)\}', data)))
def build(source, engine, entry, target):
    shutil.copytree(source, target)
    for i in range(3):
        result = subprocess.run([engine, '-no-shell-escape', '-halt-on-error',
                                 '-interaction=nonstopmode', entry+'.tex'],
                                cwd=target, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if i == 0 and (target/'references.bib').exists():
            run('bibtex',entry,cwd=target)
            if read(target/(entry+'.bbl')) != read(source/(entry+'.bbl')):
                raise ValueError('BibTeX 著录变化')
        if result.returncode:
            print(result.stdout.decode(errors='replace')[-4500:])
            result.check_returncode()
    log = read(target/(entry+'.log'))
    issues = re.findall(r'.*(?:Missing character|undefined references|multiply defined|Overfull \\[hv]box|There were undefined citations|Rerun to get cross-references right).*', log)
    if issues:
        raise ValueError(issues)
    return indexes(target/(entry+'.aux'))
def check(row):
    en = ROOT/row['original']
    zh = ROOT/row['entrypoint']
    review = json.loads(read(ROOT/row['review']))
    cmd = [sys.executable, 'tools/structure.py', str(en.parent/'build'), str(zh.parent)]
    structural = json.loads(subprocess.check_output(cmd))
    if not structural['ok'] or {k:v for k,v in structural['counts'].items() if v} != {k:v for k,v in review['structure'].items() if v}:
        raise ValueError('结构记录不一致')
    with TemporaryDirectory() as tmp:
        a = build(en.parent/'build', 'pdflatex', review.get('english_entry','paper'), Path(tmp)/'en')
        b = build(zh.parent, 'xelatex', 'main', Path(tmp)/'zh')
        if a != b or (len(a[0]), len(a[1])) != (review['numbered_labels'], review['bibcite_count']):
            raise ValueError('标签、编号或文献引用变化')
        print(row['index'], structural['counts'], 'aux OK')
if __name__ == '__main__':
    run(sys.executable, str(ROOT/'verify.py'))
    plan = json.loads(read(ROOT/'progress.json'))
    lean = json.loads(read(Path('openai_math/lean_zh/manifest.json')))['summary']
    import gzip
    with gzip.open('openai_math/lean_zh/paths.txt.gz', 'rt', encoding='utf8') as f:
        total=sum(1 for line in f if line.strip())
    msg = (f"全文 {plan['completed_count']} / {plan['current_total']}，另列 VP 旧稿。"
           f"合订本 {plan['pages']} 页。Lean 副本 {lean['lean']} / {total}，"
           f"余 {total-lean['lean']} 个文件，已译 {lean['translated']} 处注释。")
    print(msg)
    if os.getenv('GITHUB_STEP_SUMMARY'):
        with open(os.environ['GITHUB_STEP_SUMMARY'], 'a', encoding='utf8') as f:
            print(msg, file=f)
    for row in plan['papers']:
        if row['index'] >= 128:
            check(row)

"""Compare fixed source and translated 019 using the unchanged shared checker."""
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import tempfile

mapping = [
    (51, 159, 'intro019.tex'), (160, 467, 'sec23.tex'),
    (468, 664, 'sec4a.tex'), (665, 803, 'sec5b6.tex')
]
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def run(root):
    m = root / 'math_translation'
    src, dst = m/'original/0019/build', m/'translated/0019'
    qa = m/'qa/0019'
    checker = m/'scripts/check_translation.py'
    assert sha(checker) == '53893b8ffd2c1562a27d886cec21e25944f357139184ae04663285dbd4eca7b0'
    module = importlib.util.module_from_spec(spec := importlib.util.spec_from_file_location('checker', checker))
    sys.dont_write_bytecode = True
    spec.loader.exec_module(module)
    source = (src/'main.tex').read_text()
    lines = source.splitlines(keepends=True)
    forms = lambda text: Counter(re.sub(r'\s+', '', x.group()) for x in module.MATH.finditer(text))
    displays = lambda text: [re.sub(r'\s+', '', x.group()) for x in module.MATH.finditer(text)
                             if x.group().startswith((r'\[',r'\begin'))]
    anchor = module.ANCHOR
    bib = re.compile(r'^@\w+\{([^,]+),', re.M)
    cites = {key.strip() for kind, field in anchor.findall(source) if kind=='cite' for key in field.split(',')}
    labels = Counter(field for kind,field in anchor.findall(source) if kind=='label')
    refed = {field for kind,field in anchor.findall(source) if kind in ('ref','eqref')}
    assert refed <= set(labels) and max(labels.values()) == 1
    keys = bib.findall((src/'references.bib').read_text())
    assert keys == bib.findall((dst/'references.bib').read_text()) and cites <= set(keys)
    report = dict(checker_sha256=sha(checker), source_tex_sha256=sha(src/'main.tex'), main_tex_sha256=sha(dst/'main.tex'),
                  per_part=[], unique_labels=len(labels), distinct_cited_keys=len(cites), bibliography_entries=len(keys),
                  natural_language_formula_mappings=[], proof_environments=source.count(r'\begin{proof}'),
                  theorem_environments=source.count(r'\begin{theorem}'), propositions=source.count(r'\begin{proposition}'),
                  lemmas=source.count(r'\begin{lemma}'), corollaries=source.count(r'\begin{corollary}'),
                  sections=source.count(r'\section{'), expected_bibliography_keys=keys,
                  all_ref_eqref_keys_defined=True, cited_bibliography_keys=sorted(cites), method=
                  '逐部分比对含定界符的完整公式多重集，仅归一化空白；另核对展示公式的顺序、全部锚点及环境顺序。对可选引文定位核对数字、条款字母和出现次数。')
    note_re = re.compile(r'\\cite\[([^\]]*)\]\{([^}]+)\}')
    locator_tokens = lambda s: re.findall(r'\d+(?:\.\d+)*|\([ivx]+\)|\b[A-Z]\b', s)
    results = []
    src_wrap = source.split(r'\begin{abstract}',1)[0]
    tr_wrap = (dst/'main.tex').read_text()
    for macro in [r'\newcommand', r'\DeclareMathOperator']:
        # Upstream's first engine-only \DoNotLoadEpstopdf definition has no mathematical role.
        patt = re.compile(re.escape(macro) + r'\{\\([^}]+)\}\{([^\n]+)\}')
        expected = [(name, val) for name,val in patt.findall(src_wrap) if name!='DoNotLoadEpstopdf']
        got = dict(patt.findall(tr_wrap))
        assert all(got.get(n)==val for n,val in expected), [(n,v,got.get(n)) for n,v in expected if got.get(n)!=v]
    th = re.compile(r'\\newtheorem\{([^}]+)\}(\[[^\]]+\])?\{[^}]+\}(\[[^\]]+\])?')
    assert th.findall(src_wrap)==th.findall(tr_wrap)
    assert r'\numberwithin{equation}{section}' in tr_wrap
    assert all(re.search(r'\\input\{(?:.*/)?'+re.escape(Path(p).stem)+r'(?:\.tex)?\}', tr_wrap) for _,_,p in mapping)
    assert r'\bibliography{references}' in tr_wrap
    with tempfile.TemporaryDirectory() as tmp:
        for low,high,filename in mapping:
            a=''.join(lines[low-1:high])
            b=(dst/filename).read_text()
            srcpart=Path(tmp)/filename
            srcpart.write_text(a)
            public=module.compare(srcpart,dst/filename)
            eq = forms(a) == forms(b)
            seq=displays(a) == displays(b)
            env=module.ENVIRONMENT.findall(a)==module.ENVIRONMENT.findall(b)
            A=note_re.findall(a); B=note_re.findall(b)
            loc=Counter((k,tuple(locator_tokens(t))) for t,k in A)==Counter((k,tuple(locator_tokens(t))) for t,k in B)
            results.append(dict(file=filename, source_lines=[low,high], translation_sha256=sha(dst/filename),
                                public_checker=public, exact_formula_multiset_equal=eq, display_order_equal=seq,
                                ordered_environment_sequence_equal=env, display_formulas=len(displays(a)),
                                source_optional_citation_locators=A, translated_optional_citation_locators=B,
                                citation_locator_tokens_equal=loc))
    report['per_part']=results
    report['math_fragments']=sum(p['public_checker']['source_math_fragments'] for p in results)
    report['display_formulas']=sum(p['display_formulas'] for p in results)
    report['result']='pass' if all(all(p[k] for k in ('exact_formula_multiset_equal','display_order_equal','ordered_environment_sequence_equal','citation_locator_tokens_equal')) and all(p['public_checker'][k] for k in ('math_equal','anchors_equal','environment_counts_equal')) for p in results) else 'failure'
    qa.mkdir(parents=True,exist_ok=True)
    (qa/'structure.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
    print(report['result'],report['math_fragments'],report['display_formulas'])
    for p in results:
        print(p['file'],[k for k,v in p.items() if v is False],p['public_checker']['math_differences'])
    return report['result']=='pass'

if __name__=='__main__':
    raise SystemExit(0 if run(Path(__file__).resolve().parents[3]) else 1)

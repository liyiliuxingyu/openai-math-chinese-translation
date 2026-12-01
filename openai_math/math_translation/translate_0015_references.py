#!/usr/bin/env python3
"""Retain original bibliography metadata and append exact Chinese work titles."""
from pathlib import Path
from collections import Counter
import hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parent
SRC=ROOT/'qa/0015/source_parts/references.tex'
DST=ROOT/'translated/0015/references.tex'
QA=ROOT/'qa/0015'
NOTICE='% 原稿遵循 Apache-2.0 许可；本文件附中文题名并翻译说明文字，2026-11-16。\n'
titles={
 'On two conjectures in birational algebraic geometry':'论双有理代数几何中的两个猜想',
 'Reconstruction of function fields':'函数域的重构',
 r'Milnor $K_2$ and field homomorphisms':r'Milnor $K_2$与域同态',
 'Reconstruction of higher-dimensional function fields':'高维函数域的重构',
 r'Reconstructing function fields from Milnor $K$-theory':r'由 Milnor $K$理论重构函数域',
 'The Bogomolov--Pop reconstruction theorem':'Bogomolov--Pop 重构定理',
 'On the birational anabelian program initiated by Bogomolov I':'论 Bogomolov 发起的双有理远阿贝尔纲领 I',
 'On the minimized decomposition theory of valuations':'论赋值的极小化分解理论',
 'On the nature of base fields':'论基域的性质',
 r'Reconstruction of function fields from their pro-$\ell$ abelian divisorial inertia':r'由 pro-$\ell$阿贝尔除子惯性重构函数域',
 'Boundedness of regular del Pezzo surfaces over imperfect fields':'非完美域上正则 del Pezzo 曲面的有界性',
 'The Stacks Project':'Stacks 项目',
 r'Reconstructing function fields from rational quotients of mod-$\ell$ Galois groups':r'由模$\ell$ Galois 群的有理商重构函数域',
 r'Recovering function fields from their integral $\ell$-adic cohomology with the Galois action':r'由带 Galois 作用的整系数$\ell$进上同调恢复函数域',
 'A Torelli theorem for higher-dimensional function fields':'高维函数域的 Torelli 定理',
 r'Algebraic dependence and Milnor $K$-theory':r'代数相关性与 Milnor $K$理论',
}
source=SRC.read_text();text=source;edits=[]
for original,translated in titles.items():
    old=r'\emph{'+original+'}'
    new=old+'〔中文题名：'+translated+'〕'
    assert text.count(old)==1,original
    text=text.replace(old,new)
    edits.append({'kind':'work_title','source':old,'translation':new,'count':1})
for old,new,kind in [
 ('in Algebraic Geometry and Analytic Geometry (Tokyo, 1990),','载 Algebraic Geometry and Analytic Geometry (Tokyo, 1990)〔中文文集题名：代数几何与解析几何〕,','booktitle'),
 ('in Surveys in Differential Geometry, Vol.~XIII,','载 Surveys in Differential Geometry〔中文文集题名：微分几何综述〕, Vol.~XIII,','booktitle'),
 ('OpenAI Math Release preprint','OpenAI Math Release 预印本','prose'),
 ('2026, Sections~4--6.','2026，第~4--6~节。','prose'),
 ('with the appendix ','附录为 ','prose'),
 (' by A.~Topaz.','，作者为 A.~Topaz。','prose'),
 ('preprint, 2018.','预印本，2018。','prose'),
 ('Specific tags are cited in the text.','正文中引用具体标签。','prose'),
 ('preprint, 2019, version~1.','预印本，2019，第~1~版。','prose'),
 ('preprint, 2021, version~3.','预印本，2021，第~3~版。','prose'),
 ('preprint, 2022.','预印本，2022。','prose'),
]:
    assert text.count(old)==1,old
    text=text.replace(old,new)
    edits.append({'kind':kind,'source':old,'translation':new,'count':1})
for old,new in [('重构定理〕,',r'\mbox{重构定理〕,}'),('理论〕,',r'\mbox{理论〕,}')]:
    count=text.count(old);assert count>=1
    text=text.replace(old,new)
    edits.append({'kind':'layout','source':old,'translation':new,'count':count})
DST.write_text(NOTICE+text)
restored=text
for item in reversed(edits):
    assert restored.count(item['translation'])==item['count'],item
    restored=restored.replace(item['translation'],item['source'])
assert restored==source
spec=importlib.util.spec_from_file_location('checker',ROOT/'scripts/check_translation.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
source_math=Counter(checker.canonical_math(checker.body(m)) for m in checker.MATH.finditer(source))
target_math=Counter(checker.canonical_math(checker.body(m)) for m in checker.MATH.finditer(text))
added_expected=Counter(checker.canonical_math(checker.body(m)) for value in titles.values() for m in checker.MATH.finditer(value))
assert target_math==source_math+added_expected
assert Counter(checker.ANCHOR.findall(source))==Counter(checker.ANCHOR.findall(text))
report={'result':'pass','entries':len(re.findall(r'\\bibitem\{',source)),'translated_work_titles':len(titles),'translated_booktitles':2,'original_metadata_exactly_recoverable':True,'original_metadata_and_urls_retained':True,'source_sha256':hashlib.sha256(SRC.read_bytes()).hexdigest(),'translation_sha256':hashlib.sha256(DST.read_bytes()).hexdigest(),'edits':edits}
(QA/'reference_translation_audit.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
math={'result':'pass','original_math_fragments':sum(source_math.values()),'translated_math_fragments':sum(target_math.values()),'original_math_fragments_removed':0,'math_fragments_duplicated_in_bilingual_titles':sum(added_expected.values()),'added_expected':dict(added_expected),'original_math':dict(source_math)}
(QA/'bibliography_math_check.json').write_text(json.dumps(math,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='edits'},ensure_ascii=False));print(json.dumps(math,ensure_ascii=False))

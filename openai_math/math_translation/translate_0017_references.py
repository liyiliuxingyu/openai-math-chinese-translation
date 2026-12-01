#!/usr/bin/env python3
"""Preserve every original bibliographic field and add Chinese title translations."""
from collections import Counter
from pathlib import Path
import hashlib, json, re

ROOT=Path(__file__).resolve().parent
QA=ROOT/'qa/0017'
SOURCE=QA/'source_parts/references.bib'
TARGET=ROOT/'translated/0017/references.bib'
TITLES={
    'Bogomolov1991':'论双有理代数几何中的两个猜想',
    'BT2011':'高维函数域的重构',
    'MS1982':r'Severi--Brauer 簇的 $K$ 上同调与范数剩余同态',
    'PopMin2015':'论赋值的极小化分解理论',
    'Topaz2019':r'从带 Galois 作用的整系数 $\ell$ 进上同调恢复函数域',
    'Pop2018':r'从 pro-$\ell$ 阿贝尔除子惯性重构函数域',
    'Stacks':'Stacks 项目',
    'PopBI2012':'论 Bogomolov 发起的双有理远阿贝尔纲领 I',
    'PopGraphs2012':'从分解图恢复函数域',
    'EGAIV3':'代数几何基础 IV：概形及概形态射的局部研究，第三部分',
    'Tanaka2023':'非完美域上正则 del Pezzo 曲面的有界性',
    'DeligneSGA4half':r'$\ell$ 进上同调中的有限性定理',
    'BT2008':'函数域的重构',
    'TopazRat2016':r'从模 $\ell$ Galois 群的有理商重构函数域',
    'Silberstein2013':'远阿贝尔相交理论 I：Bogomolov--Pop 猜想及其应用',
    'TopazTorelli2025':'高维函数域的一个 Torelli 型定理',
    'BT2002':'函数域 Galois 群中的对易元素',
    'TopazCL2017':'Galois 群的可对易提升子群 II',
    'ADF2020':'局部结构空间上的逼近定理',
    'GrothHilbert1961':'代数几何中的构造技术与存在定理 IV：Hilbert 概形',
}
BOOKTITLES={
    'Bogomolov1991':'代数几何与解析几何',
    'PopGraphs2012':'数论、分析与几何：纪念 Serge Lang',
    'DeligneSGA4half':r'平展上同调（SGA 4\,1/2）',
    'BT2002':'动机、多重对数与 Hodge 理论，第一部分',
    'GrothHilbert1961':'Bourbaki 研讨班：1960/61 年度，第 205--222 讲',
}
PROSE={
    ('PopMin2015','note'):'附 Adam Topaz 撰写的附录《论基域的本性》',
    ('Topaz2019','note'):'第 1 版',
    ('Pop2018','note'):'第 1 版',
    ('Stacks','note'):'正文中引用具体标签；访问日期：2026 年 9 月 23 日',
    ('PopBI2012','note'):'定理 2.1；2011 年 3 月 19 日的作者版本，第 6 页',
    ('PopGraphs2012','note'):'主定理及定理 45；事实／定义 43',
    ('EGAIV3','note'):r'与 Jean Dieudonn\'e 合作撰写',
    ('Tanaka2023','note'):'第 4 版，命题 5.3',
    ('Silberstein2013','note'):'第 2 版',
    ('TopazTorelli2025','note'):'对引理 A.7 的引用指向 arXiv:1705.01084v3；链接同前',
    ('GrothHilbert1961','note'):'第 221 讲',
}
def entries(text):
    ms=list(re.finditer(r'(?m)^@\w+\{([^,]+),',text))
    return [(m.group(1),m.start(),ms[i+1].start() if i+1<len(ms) else len(text)) for i,m in enumerate(ms)]
def span(text,field):
    m=re.search(r'(?m)^\s*'+field+r'\s*=\s*\{',text)
    if not m:return None
    depth=1
    for i in range(m.end(),len(text)):
        if i and text[i-1]=='\\':continue
        if text[i]=='{':depth+=1
        elif text[i]=='}':
            depth-=1
            if depth==0:return m.end(),i
    raise ValueError(field)
def maths(s):return Counter(re.sub(r'\s+','',m) for m in re.findall(r'(?<!\\)\$(.*?)(?<!\\)\$',s,re.S))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')

source=SOURCE.read_text(); assert {k for k,_,_ in entries(source)}==set(TITLES)
parts=[];audit=[]
for key,a,b in entries(source):
    body=source[a:b];changes=[]
    for field,translations in [('title',TITLES),('booktitle',BOOKTITLES)]:
        bounds=span(body,field)
        if not bounds:
            assert key not in translations
            continue
        first,last=bounds;old=body[first:last];chinese=translations[key]
        assert maths(old)==maths(chinese),(key,field)
        new=old+'{〔中文题名：'+chinese+'〕}'
        changes.append((first,last,new));audit.append({'key':key,'field':field,'original':old,'chinese':chinese,'translated':new})
    for field in ['howpublished','note']:
        bounds=span(body,field)
        if bounds:
            first,last=bounds;old=body[first:last];chinese=PROSE[(key,field)]
            new=old+'{〔中文：'+chinese+'〕}'
            changes.append((first,last,new));audit.append({'key':key,'field':field,'original':old,'chinese':chinese,'translated':new})
    for first,last,new in sorted(changes,reverse=True):body=body[:first]+new+body[last:]
    parts.append(body)
header=(QA/'translation_header.txt').read_text()
translated=header+'\n'+''.join(parts);TARGET.write_text(translated)
src={k:source[a:b] for k,a,b in entries(source)};dst={k:translated[a:b] for k,a,b in entries(translated)}
assert list(src)==list(dst)
for key,body in dst.items():
    changes=[]
    for row in audit:
        if row['key']==key:
            a,b=span(body,row['field']);assert body[a:b]==row['translated'];changes.append((a,b,row['original']))
    for a,b,old in sorted(changes,reverse=True):body=body[:a]+old+body[b:]
    assert body==src[key],key
urls=lambda s:re.findall(r'https?://[^\s{}]+',s)
assert urls(source)==urls(translated)
report={'reference_entries':20,'bilingual_booktitles':5,'bilingual_appendix_titles':1,'original_titles_preserved':True,'all_original_metadata_preserved':True,'all_urls_in_original_order_preserved':True,'chinese_titles_case_protected':True,'source_sha256':sha(SOURCE),'translated_sha256':sha(TARGET),'field_changes':audit}
write(QA/'reference_translation_audit.json',report)
write(QA/'bibliography_field_check.json',{'result':'pass','database_entries':20,'title_fields':20,'booktitle_fields':5,'all_original_metadata_exactly_reconstructed_after_reversing_documented_translations':True,'all_bilingual_title_fields_preserve_source_math':True,'source_sha256':sha(SOURCE),'translation_sha256':sha(TARGET)})
print(json.dumps({'translated_titles':20,'bilingual_booktitles':5,'translated_prose_fields':11,'changed_fields':len(audit)},ensure_ascii=False))

#!/usr/bin/env python3
"""Preserve every original bibliographic field and add Chinese title translations."""
from collections import Counter
from pathlib import Path
import hashlib, json, re

ROOT=Path(__file__).resolve().parent
QA=ROOT/'qa/0016'
SOURCE=QA/'source_parts/references/references.bib'
TARGET=ROOT/'translated/0016/references/references.bib'
TITLES={
    'Hall2015':'典群与几何',
    'BlochKato1986':r'$p$ 进平展上同调',
    'BogomolovTschinkel2009':r'Milnor $K_2$ 与域同态',
    'BogomolovTschinkel2012':'双有理远阿贝尔几何导论',
    'CadoretPirutka2021':r'从 Milnor $K$ 理论重构函数域',
    'Milnor1970':r'代数 $K$ 理论与二次型',
    'Topaz2023':r'代数相关性与 Milnor $K$ 理论',
    'Topaz2016':r'从模 $\ell$ Galois 群的有理商重构函数域',
}
BOOKTITLES={
    'BogomolovTschinkel2009':'几何、分析与代数几何：《微分几何杂志》四十年',
    'BogomolovTschinkel2012':'代数几何的当前进展',
}
PROSE={
    ('Hall2015','howpublished'):'讲义，密歇根州立大学',
    ('Hall2015','note'):'2015 年 5 月 6 日版本',
    ('CadoretPirutka2021','note'):'文中带编号的引文定位均指 2019 年 8 月 28 日的作者版本',
    ('Topaz2023','note'):'2023 年 1 月 18 日的作者版本；初版为 arXiv:2211.14665（2022 年）',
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
report={'reference_entries':8,'bilingual_booktitles':2,'original_titles_preserved':True,'all_original_metadata_preserved':True,'all_urls_in_original_order_preserved':True,'chinese_titles_case_protected':True,'source_sha256':sha(SOURCE),'translated_sha256':sha(TARGET),'field_changes':audit}
write(QA/'reference_translation_audit.json',report)
write(QA/'bibliography_field_check.json',{'result':'pass','database_entries':8,'title_fields':8,'booktitle_fields':2,'all_original_metadata_exactly_reconstructed_after_reversing_documented_translations':True,'all_bilingual_title_fields_preserve_source_math':True,'source_sha256':sha(SOURCE),'translation_sha256':sha(TARGET)})
print(json.dumps({'translated_titles':8,'bilingual_booktitles':2,'translated_prose_fields':4,'changed_fields':len(audit)},ensure_ascii=False))

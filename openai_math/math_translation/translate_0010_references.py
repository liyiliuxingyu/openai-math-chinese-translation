#!/usr/bin/env python3
"""Add Chinese bibliography titles and translate notes, preserving source metadata."""
from pathlib import Path
import hashlib, json, re
ROOT=Path(__file__).resolve().parent
source=ROOT/'qa/0010/source_parts/references.bib'
target=ROOT/'translated/0010/references.bib'
titles={
 'RivoalZudilin2003':'与 Catalan 常数相关的数的丢番图性质',
 'Zudilin2003':r'Catalan 常数的一个 Ap\'ery 型差分方程',
 'KrattenthalerZudilin2019':'由无理性问题启发的超几何研究',
 'Rivoal2006Catalan':r'Euler 数、Pad\'e 逼近与 Catalan 常数',
 'KrattenthalerRivoal2008Catalan':'论 Catalan 常数的一个线性式',
 'Eskandari2026Approximations':'Catalan 常数的改进有理逼近',
 'Zudilin2019':'Catalan 常数及其相关数的算术',
 'Zagier1997':'Newman 对素数定理的简短证明',
 'Sun2026':'Catalan 常数是无理数',
 'Apery1979':r'$\zeta 2$ 与 $\zeta 3$ 的无理性',
 'Beukers1979':r'关于 $\zeta(2)$ 与 $\zeta(3)$ 无理性的一则注记',
 'LaiZhou2022':r'$\zeta(5),\zeta(7),\ldots,\zeta(35)$ 中至少有两个无理数',
 'Fischler2020':r'Dirichlet 特征标的 $L$ 函数值的无理性',
 'Nesterenko2016Catalan':'论 Catalan 常数',
 'Viola2022Catalan':'Catalan 常数的有理逼近',
 'CalegariDimitrovTang2024':r'$1$、$\zeta(2)$ 与 $L(2,\chi_{-3})$ 的线性无关性',
 'Calegari2005':r'小素数 $p$ 情形下某些 $p$ 进周期的无理性',
 'CalegariDimitrovTang2025':'算术 holonomy 界与有效丢番图逼近',
 'Zudilin2017Determinantal':'研究无理性的一种行列式方法',
 'Forrester2018Andreief':r'认识 Andr\'eief（波尔多，1886 年）与 Andreev（哈尔科夫，1882--83 年）',
 'Krattenthaler1999':'高等行列式演算',
 'Sarason1967':r'$H^\infty$ 中的广义插值',
 'GaroufalidisPopescu2013':'矩阵模型平面极限的解析性',
 'Saff2010':'对数势理论及其在逼近论中的应用',
 'DLMFChebyshev':'数学函数数字图书馆，第 18.5 节',
 'Descartes1637':'几何学',
 'Agol2010TwoCusps':'体积最小的可定向双曲双尖点三维流形',
 'Voight2021Quaternion':'四元数代数',
}
booktitles={'Apery1979':'Luminy 数论会议','Descartes1637':'方法谈'}
notes={
 'Zudilin2003':'10 页；预印本 arXiv:math/0201024v3',
 'KrattenthalerZudilin2019':'预印本 arXiv:1802.08856v2',
 'KrattenthalerRivoal2008Catalan':'预印本 arXiv:0810.1927v1',
 'Eskandari2026Approximations':'2026 年 9 月 22 日提交',
 'Zudilin2019':'预印本 arXiv:1804.09922v2',
 'Sun2026':'2026 年 9 月 3 日提交',
 'LaiZhou2022':'预印本 arXiv:2103.00904v2',
 'Viola2022Catalan':'与 Raffaele Marcovecchio 合作；收入第 21/2022 号报告《丢番图逼近》（Diophantische Approximationen）',
 'CalegariDimitrovTang2024':'2024 年 9 月 16 日修订',
 'CalegariDimitrovTang2025':'2025 年 10 月 5 日',
 'Zudilin2017Determinantal':'预印本 arXiv:1507.05697v2',
 'Krattenthaler1999':'67 页；arXiv:math/9902004v3',
 'DLMFChebyshev':'公式 (18.5.1)--(18.5.2)；访问日期：2026 年 9 月 24 日',
 'Descartes1637':'第三卷，第 373 页',
 'Agol2010TwoCusps':'所链接的预印本 arXiv:0804.0043v2，2010 年 5 月 18 日修订',
}

def entries(s):
    starts=list(re.finditer(r'(?m)^@(\w+)\{([^,]+),',s))
    return [(m[2],m.start(),starts[i+1].start() if i+1<len(starts) else len(s)) for i,m in enumerate(starts)]

def span(body,field):
    found=list(re.finditer(r'(?<![A-Za-z])'+field+r'\s*=\s*\{',body))
    if not found:return None
    assert len(found)==1,(field,len(found))
    start=found[0].end();depth=1;j=start
    while depth:
        if body[j]=='{' and body[j-1]!='\\':depth+=1
        elif body[j]=='}' and body[j-1]!='\\':depth-=1
        j+=1
    return start,j-1

s=source.read_text();parts=[];audit=[]
assert set(titles)=={key for key,_,_ in entries(s)}
for key,a,b in entries(s):
    body=s[a:b];edits=[]
    for field,dictionary in [('title',titles),('booktitle',booktitles)]:
        bounds=span(body,field)
        if not bounds:
            assert key not in dictionary,(key,field);continue
        assert key in dictionary,(key,field)
        x,y=bounds;old=body[x:y];new=old+'{〔中文题名：'+dictionary[key]+'〕}'
        edits.append((x,y,new));audit.append({'key':key,'field':field,'original':old,'chinese':dictionary[key],'translated':new})
    for field in ['note','howpublished']:
        bounds=span(body,field)
        if not bounds:continue
        x,y=bounds;old=body[x:y]
        new=notes.get(key,old) if field=='note' else old.replace('Preprint, ','预印本，')
        if new!=old:
            edits.append((x,y,new));audit.append({'key':key,'field':field,'original':old,'chinese':new,'translated':new})
    for x,y,new in sorted(edits,reverse=True):body=body[:x]+new+body[y:]
    parts.append(body)
header=(ROOT/'qa/0010/translation_header.txt').read_text()
translated=header+'\n'+''.join(parts);target.write_text(translated)
urls=lambda t:re.findall(r'https?://[^\s{}]+',t)
assert urls(s)==urls(translated[len(header):])
assert [k for k,_,_ in entries(s)]==[k for k,_,_ in entries(translated)]
report={'reference_entries':len(titles),'bilingual_booktitles':len(booktitles),'original_titles_preserved':True,'all_urls_in_original_order_preserved':True,'chinese_titles_case_protected':True,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'translated_sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'field_changes':audit}
(ROOT/'qa/0010/reference_translation_audit.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'translated_titles':len(titles),'bilingual_booktitles':len(booktitles),'changed_fields':len(audit),'bytes':target.stat().st_size},ensure_ascii=False))

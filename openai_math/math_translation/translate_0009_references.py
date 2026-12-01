#!/usr/bin/env python3
"""Translate all titles and explanatory bibliography text, preserving source metadata."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent
source=ROOT/'qa/0009/source_parts/references.bib'
target=ROOT/'translated/0009/references.bib'
titles={
'BCDT2001':r'论 $\mathbf Q$ 上椭圆曲线的模性：野分歧 3 进习题',
'BirchSwinnertonDyer1965':'椭圆曲线札记，II',
'Tate1966':'论 Birch 与 Swinnerton-Dyer 的猜想及一个几何类似物',
'GrossZagier1986':r'Heegner 点与 $L$ 级数的导数',
'Kolyvagin1990':'Euler 系统',
'Skinner2020':'Gross、Zagier 与 Kolyvagin 的一个定理的逆命题',
'Kim2023SoftConverse':r'论 Gross--Zagier 与 Kolyvagin 定理的软 $p$-逆命题',
'Zhang2014Heegner':'Selmer 群与 Heegner 点的不可整除性',
'CGLS2022':'论有理椭圆曲线在 Eisenstein 素数处的反分圆 Iwasawa 理论',
'BurungaleTian2026':r'Gross--Zagier、Kolyvagin 与 Rubin 定理的一个秩零 $p$-逆命题',
'KellerYin2024':r'在 Eisenstein 素数处具有潜在良普通约化的椭圆曲线的 $p$-逆命题',
'Smith2025':'Birch 与 Swinnerton-Dyer 猜想蕴含 Goldfeld 猜想',
'DokchitserDokchitser2010':'论模平方的 Birch--Swinnerton-Dyer 商',
'Kato2004':r'$p$ 进 Hodge 理论与模形式 zeta 函数的值',
'FerreroWashington1979':r'阿贝尔数域的 Iwasawa 不变量 $\mu_p$ 为零',
'Chevalley1935':'Artin 的一个假说的证明',
'Warning1935':'关于 Chevalley 前述工作的注记',
'Nekovar2006':'Selmer 复形',
'Howard2012':'Heegner 点 Kolyvagin 系统',
'CaiShuTian2014':'显式 Gross--Zagier 与 Waldspurger 公式',
'Manin1972':'抛物点与模曲线的 zeta 函数',
'Drinfeld1973':'关于模曲线的两个定理',
'Cassels1965':'亏格为 1 的曲线上的算术，VIII：论 Birch 与 Swinnerton-Dyer 的猜想',
'MilneADT2006':'算术对偶定理',
'Serre1968':r'阿贝尔 $\ell$ 进表示与椭圆曲线',
'Serre1972':'椭圆曲线上有限阶点的 Galois 性质',
'RadziwillSoundararajan2015':r'椭圆曲线二次扭曲的中心 $L$ 值的矩与分布',
'Iwaniec1990':r'论模 $L$ 函数在临界点的消失阶',
'HeathBrown1995':'实特征标和的一个均值估计',
'FriedlanderIwaniec2010':'筛法论',
'HoffsteinLuo1997':r'$L$ 级数的非零性与组合筛',
'GelbartJacquet1978':r'$\mathrm{GL}(2)$ 与 $\mathrm{GL}(3)$ 的自守表示之间的一个关系',
'Waldspurger1981':'论半整数权模形式的 Fourier 系数',
'Waldspurger1983':'Shimura 对应',
'JetchevKane2010':'Heegner 点的等分布与三元二次型',
'CornutJetchev2013':'四元数代数约化映射的提升',
'Weil1964':'论某些酉算子群',
'Faltings1983':'数域上阿贝尔簇的有限性定理',
'Bogomolov1981Points':'阿贝尔簇上的有限阶点',
'Deligne1969':r'模形式与 $\ell$ 进表示',
'Carayol1986':r'论与 Hilbert 模形式相伴的 $\ell$ 进表示',
'Monsky1996':'Birch--Stephens 定理的推广，I：模曲线',
'BurungaleSkinner2024Appendix':r'CM 椭圆曲线的一个 $p$-逆命题',
'BurungaleCastellaSkinnerTian2022':r'$p^{\infty}$-Selmer 群与 CM 椭圆曲线上的有理点',
'Kriz2022CM':'超奇异主猜想、Sylvester 猜想与 Goldfeld 猜想',
'HeathBrownChevalleyWarning':'关于 Chevalley--Warning 定理的一个注记',
'Chaiken1982':'全子式矩阵树定理的一个组合证明',
'Gross1987Heights':r'高度与 $L$ 级数的特殊值',
'Shimura1973HalfIntegral':'论半整数权模形式',
'Ramsey2006HalfIntegral':r'半整数权的几何模形式与 $p$ 进模形式',
'OpenAIGoldfeldTwoConverse2026':r'Goldfeld 的解析密度猜想与椭圆曲线的 $2$-逆命题',
}
booktitles={
'Tate1966':'Bourbaki 讨论班',
'Kolyvagin1990':'Grothendieck 纪念文集，第二卷',
'Waldspurger1983':'1983 年华沙国际数学家大会论文集',
'Deligne1969':'Bourbaki 讨论班，1968/69',
'Gross1987Heights':'数论（加拿大魁北克省蒙特利尔，1985 年）',
}
note_replacements={
r"Expos{\'e} 306;":'第 306 讲；',
r"Expos{\'e} 355 (1969);":'第 355 讲（1969 年）；',
'Theorem~2.6 numbering in':'定理~2.6 的编号依据',
"English translation of Funktsional'nyi Analiz i ego Prilozheniya 7 (1973), no.~2, 83--84;":"Funktsional'nyi Analiz i ego Prilozheniya 第 7 卷（1973 年）第~2 期，第 83--84 页的英译本；",
'English translation of Izv. Akad. Nauk SSSR Ser. Mat. 44 (1980), no. 4, 782--804;':'Izv. Akad. Nauk SSSR Ser. Mat. 第 44 卷（1980 年）第 4 期，第 782--804 页的英译本；',
'With an appendix by David E. Rohrlich;':'附 David E. Rohrlich 撰写的附录；',
'section numbering in the':'节编号依据',
'section numbering in':'节编号依据',
'equation numbering in':'公式编号依据',
'Version 3, 19 October 2024; Theorems A.1, A.3 and Remark A.5;':'第 3 版，2024 年 10 月 19 日；定理 A.1、A.3 及注 A.5；',
'Preprint, version 5, 19 October 2022;':'预印本，第 5 版，2022 年 10 月 19 日；',
'text at':'文本见',
'{primary text}':'{原文}',
'{chapter reprint}':'{章节重印本}',
"{author's electronic edition}":'{作者电子版}',
'{1989 reprint of the 1968 text}':'{1968 年原文的 1989 年重印本}',
'{complete text}':'{全文}',
"{authors' version}":'{作者版本}',
'OpenAI Math Release preprint':'OpenAI 数学成果发布预印本',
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
        x,y=bounds;old=body[x:y];new=old
        for a,z in note_replacements.items():new=new.replace(a,z)
        if key=='BurungaleSkinner2024Appendix' and field=='howpublished':
            new=r'Levent Alp{\"o}ge、Manjul Bhargava 与 Ari Shnidman 所著 \emph{可表示为两个有理数立方之和的整数}（原题：\emph{Integers expressible as the sum of two rational cubes}）的附录 A'
        new=re.sub(r'(\\href\{https://doi\.org/[^}]+\})\{(doi:[^}]+)\}',r'\1{\\nolinkurl{\2}}',new)
        if new!=old:
            edits.append((x,y,new));audit.append({'key':key,'field':field,'original':old,'chinese':new,'translated':new})
    for x,y,new in sorted(edits,reverse=True):body=body[:x]+new+body[y:]
    parts.append(body)
header=(ROOT/'qa/0009/translation_header.txt').read_text()
translated=header+'\n'+''.join(parts);target.write_text(translated)
urls=lambda t:re.findall(r'https?://[^\s{}]+',t)
assert urls(s)==urls(translated[len(header):])
assert [k for k,_,_ in entries(s)]==[k for k,_,_ in entries(translated)]
report={'reference_entries':len(titles),'bilingual_booktitles':len(booktitles),'original_titles_preserved':True,'all_urls_in_original_order_preserved':True,'chinese_titles_case_protected':True,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'translated_sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'field_changes':audit}
(ROOT/'qa/0009/reference_translation_audit.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'translated_titles':len(titles),'bilingual_booktitles':len(booktitles),'changed_fields':len(audit),'bytes':target.stat().st_size},ensure_ascii=False))

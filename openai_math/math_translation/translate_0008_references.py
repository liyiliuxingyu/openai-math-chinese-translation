#!/usr/bin/env python3
"""Add Chinese reference titles, retaining all original bibliographic data."""
from pathlib import Path
import re, json, hashlib
ROOT=Path(__file__).resolve().parent
source=ROOT/'qa/0008/source_parts/references/references.bib'
target=ROOT/'translated/0008/references/references.bib'
titles={
'SilverbergZarhin1995':'阿贝尔簇的半稳定约化与挠子群',
'PointwiseTwoConverse':r'具有有理二挠点的椭圆曲线的逐点 $2$-逆命题',
'UnrestrictedTwoConverse':r'Goldfeld 的解析密度猜想与椭圆曲线的 $2$-逆命题',
'OddRegularFontaineMazurAtTwo':'素数 2 处的 Fontaine--Mazur 模性',
'Silverman2009':'椭圆曲线的算术',
'Cassels1962':'亏格为 1 的曲线上的算术，IV：主猜想的证明',
'PoonenStoll1999':'极化阿贝尔簇上的 Cassels--Tate 配对',
'BoschLutkebohmertRaynaud1990':r'N{\'e}ron 模型',
'Davenport2000':'乘法数论',
'Neukirch1999':'代数数论',
'GreenTao2010':'素数中的线性方程',
'GreenTao2012':r'M{\"o}bius 函数与幂零序列强正交',
'GreenTaoZiegler2012':r'Gowers $U^{s+1}[N]$ 范数的一个逆定理',
'GreenTaoZiegler2024Erratum':r'《Gowers $U^{s+1}[N]$ 范数的一个逆定理》勘误',
'Voight2021':'四元数代数',
'Pazuki2012':'Theta 高度与 Faltings 高度',
'Javanpeykar2014':'Belyi 曲线的 Arakelov 不变量的多项式界',
'GaudronRemond2014':'极化与同源',
'Faltings1983':'数域上阿贝尔簇的有限性定理',
'SerreTate1968':'阿贝尔簇的良约化',
'Serre1979':'局部域',
'Serre1997':'Galois 上同调',
'MilneADT2006':'算术对偶定理',
'MilneAV2008':'阿贝尔簇',
'MilneCFT2020':'类域论',
'MilneEtale2013':'平展上同调讲义',
'Mumford1970':'阿贝尔簇',
'Marker2002':'模型论导论',
'Hilbert1900':'数学问题：1900 年巴黎国际数学家大会演讲',
'DavisPutnamRobinson1961':'指数丢番图方程的判定问题',
'Davis1973':'Hilbert 第十问题不可解',
'Matiyasevich1970':'可枚举集合的丢番图性',
'Robinson1949':'算术中的可定义性与判定问题',
'Poonen2009':'用全称—存在量词公式在有理数中刻画整数',
'Koenigsmann2016':r'在 $\mathbb{Q}$ 中定义 $\mathbb{Z}$',
'PoonenSubrings':r'$\mathbb{Q}$ 的大子环上的 Hilbert 第十问题与 Mazur 猜想',
'PoonenSurvey':'数论中的不可判定性',
'Deligne1971':'Shimura 的工作',
'Deligne1979':'Shimura 簇：模解释与典范模型的构造技术',
'Deligne1971Modular':r'模形式与 $\ell$ 进表示',
'Fontaine1994':r'半稳定 $p$ 进表示',
'Faltings1989':r'晶体上同调与 $p$ 进 Galois 表示',
'Faltings1988':r'$p$ 进 Hodge 理论',
'Carayol1986':r'论与 Hilbert 模形式相伴的 $l$ 进表示',
'Cox2013':r'$x^2+ny^2$ 形式的素数：Fermat、类域论与复乘',
'Siegel1935':'论二次数域的类数',
'Zarhin1974':'关于正特征函数域上阿贝尔簇的自同态的一则注记',
'Bost1996':'稳定簇与阿贝尔簇的内蕴高度',
'Bost1996Bourbaki':r'数域上阿贝尔簇的周期与同源（根据 D. Masser 与 G. W{\"u}stholz 的工作）',
'BombieriGubler2006':'丢番图几何中的高度',
'GaudronRemondPeriods2014':'周期定理与同源的最小次数',
'vonKaenel2021':r'$\mathrm{GL}_2$ 型阿贝尔簇的有效 Shafarevich 猜想',
'Alpoge2021':'模性与有效 Mordell 定理，I',
'GarciaFritzPastenVidaux2025':'有理点存在性的有效性是不可判定的',
'PoonenRankOne2002':'利用秩为一的椭圆曲线研究代数整数环上 Hilbert 第十问题的不可判定性',
'CornelissenZahidi2007':'椭圆整除序列与关于有理点的不可判定问题',
'Scholze2013DeRham':r'刚性解析簇的 $p$ 进 Hodge 理论',
'Scholze2016DeRhamCorrigendum':r'《刚性解析簇的 $p$ 进 Hodge 理论》勘误',
'GuitartMolina2009':r'具有四元数乘法的阿贝尔 $K$ 曲面的参数化',
'Ribet1992':r'$\mathbf{Q}$ 上的阿贝尔簇与模形式',
'Pyle1995':r'$\mathbf{Q}$ 上具有大自同态代数的阿贝尔簇及其在 $\overline{\mathbf{Q}}$ 上的单分量',
'Quer2000':r'$\mathbf{Q}$-曲线与 $\mathrm{GL}_2$ 型阿贝尔簇',
'Quer2001Fields':r'$\mathbf{Q}$-曲线的定义域',
'Williams1974':'等差数列的 Mertens 定理',
'MontgomeryVaughan2007':'乘法数论 I：经典理论',
'Selberg1947':'论素数理论中的一个初等方法',
'Ribet1977Nebentypus':'与带 nebentypus 特征标的特征形式相伴的 Galois 表示',
'Zarhin2023Quaternion':'阿贝尔簇、四元数技巧与自同态',
'Mazur1995':'关于有理点拓扑的推想：更新',
'CornelissenZahidi2000':'丢番图集的拓扑：关于 Mazur 猜想的注记',
'EisentragerMillerParkShlapentokh2017':r'与 $\mathbb{Q}$ 同样容易：有理数与数域的子环上的 Hilbert 第十问题',
'MazurRubin2010':'椭圆曲线扭曲的秩与 Hilbert 第十问题',
'KoymansPagano2026':'通过加法组合学研究 Hilbert 第十问题',
'AlpogeBhargavaHoShnidman2026':'二次扩张中的秩稳定性与数域整数环上的 Hilbert 第十问题',
'DemeyerVanGeel2006':'整体域的一个存在量词整除性引理',
'Mokrani2020':r'Monsky 矩阵对 $\theta$-同余数的适配',
'WeiGuo2022':r'与 $\theta$-同余数相伴的 $2$-Selmer 群的秩',
'LongMaclachlanReid2006':'亏格为零的算术 Fuchsian 群',
'Nualart2015':'论具有亏格为 0 的 Atkin--Lehner 商的 Shimura 曲线的双曲单值化',
'DarmonGranville1995':r'论方程 $z^m=F(x,y)$ 与 $Ax^p+By^q=Cz^r$',
'MurtyPasten2013':'模形式与有效丢番图逼近',
'vonKaenel2013Preprint':'模性与模概形上的整点',
'vonKaenelKret2023':'粗 Hilbert 模概形上的整点',
'Wu2020':r'$\mathrm{GL}_2$ 型虚阿贝尔簇',
'CornelissenShlapentokh2009':'用一个全称量词在数域的大环中定义整数',
'HeathBrown1994':'同余数问题中 Selmer 群的大小，II',
}
booktitles={
'Deligne1971':'Bourbaki 讨论班，1970/71 卷，第 382--399 讲',
'Deligne1979':r'自守形式、表示与 $L$ 函数，第二部分',
'Deligne1971Modular':'Bourbaki 讨论班，1968/69 卷，第 347--363 讲',
'Fontaine1994':r'$p$ 进周期：1988 年 Bures 讨论班',
'Faltings1989':'代数分析、几何与数论',
'Bost1996Bourbaki':'Bourbaki 讨论班，1994/95 卷，第 790--804 讲',
'PoonenRankOne2002':'算法数论：第五届国际研讨会 ANTS-V，澳大利亚悉尼，2002 年 7 月，会议论文集',
'Ribet1992':'代数与拓扑 1992',
'Ribet1977Nebentypus':'单变量模函数 V',
'Zarhin2023Quaternion':r'双有理几何、K{\"a}hler--Einstein 度量与退化',
'CornelissenZahidi2000':'Hilbert 第十问题：与算术及代数几何的联系',
}
note_replacements={
'Theorem~1.1 and Section~2.1':'定理~1.1 及第~2.1 节',
'Theorem~1.1':'定理~1.1',
'Revised and with a preface by Hugh L. Montgomery.':'由 Hugh L. Montgomery 修订并作序。',
'Translated from the German by Norbert Schappacher.':'由 Norbert Schappacher 从德文译出。',
'Six-page author erratum.':'作者勘误，共六页。',
'With an appendix by Peter Bruin.':'附 Peter Bruin 撰写的附录。',
'Erratum: ibid. 75 (1984), 381,':'勘误：同刊 75 (1984)，381，',
'Translated from the French by Marvin Jay Greenberg.':'由 Marvin Jay Greenberg 从法文译出。',
'Translated from the French by Patrick Ion.':'由 Patrick Ion 从法文译出。',
'Course notes, version 2.0, March 16.':'课程讲义，第 2.0 版，3 月 16 日。',
'Course notes, version 4.03, August 6.':'课程讲义，第 4.03 版，8 月 6 日。',
'Course notes, version 2.21, March 22.':'课程讲义，第 2.21 版，3 月 22 日。',
'English title: The Diophantineness of enumerable sets.':'英文题名：The Diophantineness of enumerable sets（可枚举集合的丢番图性）。',
r"Expos{\'e} 389.":'第 389 讲。',
r"Expos{\'e} 355.":'第 355 讲。',
r"Expos{\'e} III.":'第 III 讲。',
r"Expos{\'e} 795.":'第 795 讲。',
'arXiv:2109.07917v2, November 24, 2021.':'arXiv:2109.07917v2，2021 年 11 月 24 日。',
'Author manuscript, version 3, June 23, 2006.':'作者稿，第 3 版，2006 年 6 月 23 日。',
'Corollary 1.8; see also the 2016 corrigendum.':'推论 1.8；另见 2016 年勘误。',
'Preprint arXiv:alg-geom/9208002.':'预印本 arXiv:alg-geom/9208002。',
'Author version arXiv:2010.07995v5.':'作者版本 arXiv:2010.07995v5。',
'Author preprint dated June 20, 2000.':'作者预印本，日期为 2000 年 6 月 20 日。',
'Published electronically August 10, 2026; arXiv:2412.01768v3 submitted November 24, 2025.':'2026 年 8 月 10 日电子发表；arXiv:2412.01768v3 于 2025 年 11 月 24 日提交。',
'Version of record published online December 1, 2025.':'正式出版版本于 2025 年 12 月 1 日在线发表。',
'Author manuscript dated July 11, 2005.':'作者稿，日期为 2005 年 7 月 11 日。',
'Published online September 5, 2019.':'2019 年 9 月 5 日在线发表。',
'arXiv:2210.01678v1, October 4, 2022.':'arXiv:2210.01678v1，2022 年 10 月 4 日。',
'Title-page date October 2015; repository release February 3, 2016.':'题名页日期为 2015 年 10 月；资料库发布日期为 2016 年 2 月 3 日。',
'arXiv:1310.7263v1, October 27, 2013; revised version 2, March 23, 2014.':'arXiv:1310.7263v1，2013 年 10 月 27 日；修订第 2 版，2014 年 3 月 23 日。',
'arXiv:2307.06944v1, July 13, 2023.':'arXiv:2307.06944v1，2023 年 7 月 13 日。',
'Author version arXiv:1507.03069v3, January 25, 2022.':'作者版本 arXiv:1507.03069v3，2022 年 1 月 25 日。',
'Originally published in Zapiski Nauchnykh Seminarov POMI 358 (2008), 199--223; author version arXiv:0708.3075v2, February 14, 2008.':'原刊于 Zapiski Nauchnykh Seminarov POMI 358 (2008)，199--223；作者版本 arXiv:0708.3075v2，2008 年 2 月 14 日。',
'With an appendix by Paul Monsky, pp.~365--370.':'附 Paul Monsky 撰写的附录，第~365--370 页。',
'{Source}':'{来源}',
'{Author version}':'{作者版本}',
}
def entries(s):
    starts=list(re.finditer(r'(?m)^@(\w+)\{([^,]+),',s))
    return [(m[2],m.start(),starts[i+1].start() if i+1<len(starts) else len(s)) for i,m in enumerate(starts)]
def span(body,field):
    m=re.search(r'(?m)^\s*'+field+r'\s*=\s*\{',body)
    if not m:return None
    start=m.end();depth=1;j=start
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
            assert key not in dictionary,(key,field)
            continue
        assert key in dictionary,(key,field)
        x,y=bounds;old=body[x:y];new=old+'{〔中文题名：'+dictionary[key]+'〕}'
        edits.append((x,y,new));audit.append({'key':key,'field':field,'original':old,'chinese':dictionary[key]})
    for field in ['note','howpublished']:
        bounds=span(body,field)
        if not bounds:continue
        x,y=bounds;old=body[x:y];new=old
        for e,z in note_replacements.items():new=new.replace(e,z)
        new=new.replace('OpenAI Math Release preprint','OpenAI 数学成果发布预印本')
        if new!=old:
            edits.append((x,y,new));audit.append({'key':key,'field':field,'original':old,'chinese':new})
    for x,y,new in sorted(edits,reverse=True):body=body[:x]+new+body[y:]
    parts.append(body)
header='\n'.join((ROOT/'translated/0008/main.tex').read_text().splitlines()[:3])+'\n'
translated=header+'\n'+''.join(parts)
target.write_text(translated)
assert {key for key,_,_ in entries(translated)}==set(titles)
urls=lambda t:re.findall(r'https?://[^\s{}]+',t)
assert urls(s)==urls(translated[len(header):])
(ROOT/'qa/0008/reference_translation_audit.json').write_text(json.dumps({'reference_entries':86,'original_titles_preserved':True,'all_urls_in_original_order_preserved':True,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'translated_sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'field_changes':audit},ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'translated_titles':len(titles),'bilingual_booktitles':len(booktitles),'changed_fields':len(audit),'bytes':target.stat().st_size},ensure_ascii=False))

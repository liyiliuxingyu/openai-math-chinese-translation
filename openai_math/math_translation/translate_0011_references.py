#!/usr/bin/env python3
"""Translate all bibliography titles and prose while preserving source metadata."""
from pathlib import Path
import hashlib, json, re
ROOT=Path(__file__).resolve().parent
source=ROOT/'qa/0011/source_parts/references.bib'
target=ROOT/'translated/0011/references.bib'
titles={
'Goldfeld1979':'二次数域上的椭圆曲线的若干猜想',
'Smith2025':'Birch 与 Swinnerton-Dyer 猜想蕴含 Goldfeld 猜想',
'CaiShuTian2014':'显式 Gross--Zagier 与 Waldspurger 公式',
'Kato2004':r'$p$ 进 Hodge 理论与模形式 zeta 函数的值',
'BurungaleTian2026':r'Gross--Zagier、Kolyvagin 与 Rubin 定理的一个秩零 $p$-逆命题',
'Cassels1965':'亏格为 1 的曲线上的算术，VIII：论 Birch 与 Swinnerton-Dyer 的猜想',
'Neukirch1999':'代数数论',
'RadziwillSoundararajan2015':r'椭圆曲线二次扭曲的中心 $L$ 值的矩与分布',
'Iwaniec1990':r'论模 $L$ 函数在临界点的消失阶',
'HeathBrown1995':'实特征标和的一个均值估计',
'ErdosKac1940':'加性数论函数理论中的 Gauss 误差定律',
'GrossZagier1986':r'Heegner 点与 $L$ 级数的导数',
'Kolyvagin1990':'Euler 系统',
'Waldspurger1980':'Shimura 对应',
'Waldspurger1981':'论半整数权模形式的 Fourier 系数',
'Waldspurger1983':'Shimura 对应',
'Weil1964':'论某些酉算子群',
'Deligne1969':r'模形式与 $\ell$ 进表示',
'Carayol1986':r'论与 Hilbert 模形式相伴的 $\ell$ 进表示',
'JetchevKane2011':'Heegner 点的等分布与三元二次型',
'FerreroWashington1979':r'阿贝尔数域的 Iwasawa 不变量 $\mu_p$ 为零',
'Rohrlich1984':r'论椭圆曲线的 $L$ 函数与分圆塔',
'Rohrlich1988':r'$L$ 函数与除法塔',
'Rohrlich1989':r'$\mathrm{GL}(2)$ 的 $L$ 函数的非消失',
'Tate1966':'论 Birch 与 Swinnerton-Dyer 的猜想及一个几何类似物',
'Cassels1962':'亏格为 1 的曲线上的算术，IV：主猜想的证明',
'Kramer1981':'二次扩张下椭圆曲线的算术',
'DokchitserDokchitser2011':'椭圆曲线的根数与秩的奇偶性',
'DokchitserDokchitser2010':'论模平方的 Birch--Swinnerton-Dyer 商',
'CesnaviciusImai2016':'Kramer--Tunnell 猜想的余下情形',
'IwaniecKowalski2004':'解析数论',
'FriedlanderIwaniec2010':'筛法论',
'Serre1968':r'阿贝尔 $\ell$ 进表示与椭圆曲线',
'Serre1972':'椭圆曲线有限阶点的 Galois 性质',
'Nekovar2006':'Selmer 复形',
'BreuilConradDiamondTaylor2001':r'论 $\mathbf Q$ 上椭圆曲线的模性：野性 $3$ 进练习',
'AtkinLi1978':r'新形式的扭曲与 $W$ 算子的伪特征值',
'Deuring1941':'椭圆函数域的乘子环的类型',
'BirchSwinnertonDyer1965':'椭圆曲线札记，II',
'Skinner2020':'Gross、Zagier 与 Kolyvagin 的一个定理的逆命题',
'KellerYin2024':r'在 Eisenstein 素数处具有潜在良普通约化的椭圆曲线的 $p$-逆命题',
'Howard2012':'Heegner 点 Kolyvagin 系统',
'MilneADT2006':'算术对偶定理',
'GelbartJacquet1978':r'$\mathrm{GL}(2)$ 与 $\mathrm{GL}(3)$ 的自守表示之间的一个关系',
'Faltings1983':'数域上阿贝尔簇的有限性定理',
'Bogomolov1980':r'论 $l$ 进表示的代数性',
'Monsky1996':'Birch--Stephens 定理的推广，I：模曲线',
'HoffsteinLuo1997':r'$L$ 级数的非零性与组合筛',
'Bogomolov1981':'阿贝尔簇上的有限阶点',
'BFH1990':r'模形式的 $L$ 函数及其导数的非消失定理',
'BoschLutkebohmertRaynaud1990':r'N\'eron 模型',
'MilneEC2021':'椭圆曲线',
'Drinfeld1973':'关于模曲线的两个定理',
'MilneCFT2020':'类域论',
'MilneANT2020':'代数数论',
'BlochKato1990':'动机的 L 函数与 Tamagawa 数',
'Berger2003':'Bloch 与 Kato 的指数映射：三个显式公式',
'SharifiIwasawa':'Iwasawa 理论',
'Shimura1981CriticalValues':'与半整数权模形式相伴的某些 zeta 函数的临界值',
'PalDeVeraPiquero2019':r'Saito--Kurokawa 提升的拉回及一个六次 $L$ 级数的中心值公式',
'CornutJetchev2013':'四元数代数约化映射的提升',
'Purkait2012':'论 Shimura 分解',
'BarriosEtAl2025':'二次扭曲下椭圆曲线的局部数据',
'Smith2017':r'$2^\infty$-Selmer 群、$2^\infty$-类群与 Goldfeld 猜想',
'SmithDistributionI':r'$\ell$ 次扭曲族中 $\ell^\infty$-Selmer 群的分布，I',
'SmithDistributionII':r'$\ell$ 次扭曲族中 $\ell^\infty$-Selmer 群的分布，II',
'SkinnerUrban2014':r'$\mathrm{GL}_2$ 的 Iwasawa 主猜想',
'Zhang2014':'Selmer 群与 Heegner 点的不可整除性',
'CastellaWan2024':'椭圆曲线在超奇异素数处的 Perrin-Riou 主猜想',
'BurungaleTian2020':r'Gross--Zagier、Kolyvagin 与 Rubin 定理的 $p$-逆命题',
'BurungaleCastellaSkinnerTian2022':r'$p^\infty$-Selmer 群与 CM 椭圆曲线上的有理点',
'Tian2014':'同余数与 Heegner 点',
'Kriz2022':'超奇异主猜想、Sylvester 猜想与 Goldfeld 猜想',
'BurungaleSkinner2024':r'CM 椭圆曲线的一个 $p$-逆命题',
'Chevalley1935':'Artin 的一个假说的证明',
'Yu2021':r'小素数情形下 Gross--Zagier、Kolyvagin 与 Rubin 定理的 $p$-逆命题',
'Lang1956':'有限域上的代数群',
'Warning1935':'关于前一篇论文的注记',
'OpenAITwoPrimaryBSD2026':'Selmer 余秩至多为一时的二部分 Birch--Swinnerton-Dyer 公式',
'OpenAIAllPrimeSelmer2026':'椭圆曲线在每个素数处的 Selmer 逆命题',
'MurtyMurty1991':r'模 $L$ 级数导数的均值',
'PerelliPomykala1997':r'扭曲椭圆 $L$ 函数的平均值',
'OnoSkinner1998':r'模 $L$ 函数二次扭曲的非消失',
'James1998':r'中心临界值非零的 $L$ 级数',
'Vatsal1998':'某条椭圆曲线的秩一扭曲',
'KrizLi2019':'Goldfeld 猜想与 Heegner 点之间的同余',
'KumarEtAl2024':r'模 $L$ 函数导数的矩',
'KrizNordentoft2025':r'水平 $p$ 进 $L$ 函数',
'TianYuanZhang2017':'属周期、属点与同余数问题',
'SmithCongruent2016':'同余数具有正自然密度',
'BurungaleCastellaSkinner2025':r'基变换与 $\mathrm{GL}_2$ 的 Iwasawa 主猜想',
'CastellaGrossiLeeSkinner2022':'论有理椭圆曲线在 Eisenstein 素数处的反分圆 Iwasawa 理论',
'OpenAIMeanAnalyticRank2026':'椭圆曲线二次扭曲的平均解析秩',
'Crainic2004':'论扰动引理与形变',
'Chaiken1982':'全子式矩阵树定理的一个组合证明',
'FengXiong2004':r'论秩为零的椭圆曲线 $y^2=x^3-n^2x$',
}
booktitles={
'Goldfeld1979':'数论：1979 年卡本代尔会议',
'Kato2004':r'$p$ 进上同调及算术应用（III）',
'Kolyvagin1990':'Grothendieck 纪念文集，第二卷',
'Waldspurger1983':'1983 年华沙国际数学家大会论文集',
'Deligne1969':'Bourbaki 讨论班，1968/69 年',
'BlochKato1990':'Grothendieck 纪念文集，第一卷',
}
notes={
'Smith2025':'arXiv:2503.17619，第 1 版',
'BurungaleTian2026':r'定理编号依照 arXiv:2506.03465v2（\url{https://arxiv.org/abs/2506.03465v2}）',
'Neukirch1999':'由 Norbert Schappacher 从德文译出',
'Kolyvagin1990':'所链接的章节为 2007 年重印版',
'Deligne1969':'第 355 号报告，1969 年 2 月',
'JetchevKane2011':'节编号依照 arXiv:0908.3905v1',
'Tate1966':'第 306 号报告',
'Serre1968':'McGill 大学讲义，与 Willem Kuyk 和 John Labute 合作撰写',
'BirchSwinnertonDyer1965':r'\href{https://doi.org/10.1515/crll.1965.218.79}{\nolinkurl{doi:10.1515/crll.1965.218.79}}',
'Skinner2020':r'\href{https://annals.math.princeton.edu/wp-content/uploads/annals-v191-n2-p01-s.pdf}{原文}',
'KellerYin2024':r'\href{https://arxiv.org/abs/2410.23241v1}{arXiv:2410.23241v1}',
'Howard2012':r'\href{https://doi.org/10.1112/S0010437X04000569}{\nolinkurl{doi:10.1112/S0010437X04000569}}；文本见 \href{https://arxiv.org/abs/1202.6340v1}{arXiv:1202.6340v1}',
'MilneADT2006':r'\href{https://www.jmilne.org/math/Books/ADTnot.pdf}{作者电子版}',
'GelbartJacquet1978':r'\href{https://doi.org/10.24033/asens.1355}{\nolinkurl{doi:10.24033/asens.1355}}',
'Faltings1983':r'\href{https://doi.org/10.1007/BF01388432}{\nolinkurl{doi:10.1007/BF01388432}}',
'HoffsteinLuo1997':'附 David E. Rohrlich 撰写的附录',
'Bogomolov1981':'俄文原文发表于 1980 年',
'MilneEC2021':'作者电子版',
'Drinfeld1973':'俄文原文：Funktsional. Anal. i Prilozhen. 7(2)，83--84',
'MilneCFT2020':'第 4.03 版，2020 年 8 月 6 日',
'MilneANT2020':'第 3.08 版，2020 年 7 月 19 日',
'SharifiIwasawa':'未注明日期；所用版本访问于 2026 年 9 月 23 日',
'CornutJetchev2013':'预印本中的定位信息依照 arXiv:1012.0725v1',
'Purkait2012':'第 2 版，2013 年 4 月 4 日；首次发布于 2012 年',
'BarriosEtAl2025':'第 75 号文章，39 页',
'Smith2017':'第 2 版',
'SmithDistributionI':'预印本中的定位信息依照 arXiv:2207.05674v2',
'SmithDistributionII':'预印本中的定位信息依照 arXiv:2207.05143v2',
'Kriz2022':'第 5 版；首次发布于 2020 年',
'BurungaleSkinner2024':r'L. Alp{\"o}ge、M. Bhargava 与 A. Shnidman 的《可表为两个有理数立方之和的整数》（Integers expressible as the sum of two rational cubes）第 3 版的附录 A，第 51--54 页',
'Yu2021':r'第 2 页定理 1；第 iii 页致谢',
'KrizLi2019':'80 页',
'KumarEtAl2024':'预印本中的定位信息依照 arXiv:2303.16864v2',
'KrizNordentoft2025':'第 3 版；首次发布于 2023 年',
'SmithCongruent2016':'第 2 版，2016 年 3 月 29 日',
'Crainic2004':'第 1 版，2004 年 3 月 16 日',
}
howpublished={
'SharifiIwasawa':'作者讲义',
'Yu2021':'本科毕业论文，加州理工学院',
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

def main():
    s=source.read_text();parts=[];audit=[]
    assert set(titles)=={key for key,_,_ in entries(s)}
    found_notes=set()
    for key,a,b in entries(s):
        body=s[a:b];edits=[]
        for field,dictionary in [('title',titles),('booktitle',booktitles)]:
            bounds=span(body,field)
            if not bounds:
                assert key not in dictionary,(key,field);continue
            assert key in dictionary,(key,field)
            x,y=bounds;old=body[x:y]
            # Bind the final Chinese word, bracket, and period in one short box.
            # Including the period makes BibTeX add.period$ avoid a second one.
            if key == 'Deligne1969' and field == 'title':
                assert dictionary[key].endswith('表示')
                new=old+'{〔中文题名：'+dictionary[key][:-2]+r'\mbox{表示〕.}}'
            else:
                new=old+'{〔中文题名：'+dictionary[key]+'〕}'
            edits.append((x,y,new));audit.append({'key':key,'field':field,'original':old,'chinese':dictionary[key],'translated':new})
        for field in ['note','howpublished']:
            bounds=span(body,field)
            if not bounds:continue
            x,y=bounds;old=body[x:y]
            if field=='note':
                assert key in notes,key
                new=notes[key];found_notes.add(key)
            elif key in howpublished:new=howpublished[key]
            else:
                new=old.replace('OpenAI Math Release preprint','OpenAI Math Release 预印本')
                new=re.sub(r'\{(OAI:[^{}]+)\}',lambda m:r'{\nolinkurl{'+m[1]+'}}',new)
                assert new!=old or key=='Purkait2012',key
            if new!=old:
                edits.append((x,y,new));audit.append({'key':key,'field':field,'original':old,'chinese':new,'translated':new})
        for x,y,new in sorted(edits,reverse=True):body=body[:x]+new+body[y:]
        parts.append(body)
    assert found_notes==set(notes)
    header=(ROOT/'qa/0011/translation_header.txt').read_text()
    translated=header+'\n'+''.join(parts);target.write_text(translated)
    urls=lambda t:re.findall(r'https?://[^\s{}]+',t)
    assert urls(s)==urls(translated[len(header):])
    assert [k for k,_,_ in entries(s)]==[k for k,_,_ in entries(translated)]
    report={'reference_entries':len(titles),'bilingual_booktitles':len(booktitles),'original_titles_preserved':True,'all_urls_in_original_order_preserved':True,'chinese_titles_case_protected':True,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'translated_sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'field_changes':audit}
    (ROOT/'qa/0011/reference_translation_audit.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'translated_titles':len(titles),'bilingual_booktitles':len(booktitles),'changed_fields':len(audit),'bytes':target.stat().st_size},ensure_ascii=False))
if __name__=='__main__':main()

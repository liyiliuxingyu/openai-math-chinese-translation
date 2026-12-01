#!/usr/bin/env python3
"""Translate all 28 bibliography records without removing any original field."""
from pathlib import Path
from collections import Counter
import hashlib, json, re

ROOT=Path(__file__).resolve().parent
QA=ROOT/'qa/0018'; SOURCE=QA/'source_parts/refs.bib'; TARGET=ROOT/'translated/0018/refs.bib'
TITLES={
'FM1995':'几何 Galois 表示',
'Pan2022':'剩余可约情形的 Fontaine--Mazur 猜想',
'Zhang2025':r'关于 $p=3$ 时的 Fontaine--Mazur 猜想',
'PaskunasTung2021':r'模 $p$ 的 $\mathrm{GL}_2(\mathbf Q_p)$ 表示范畴的有限性性质',
'Chenevier2014':r'预有限群的伪特征标的 $p$ 进解析空间，以及任意环上的伪表示',
'CDP2014':r'$p$ 进局部 Langlands 对应：$\mathrm{GL}_2(\mathbf Q_p)$ 的情形',
'Colmez2010':r'$\mathrm{GL}_2(\mathbf Q_p)$ 的表示与 $(\varphi,\Gamma)$ 模',
'Katz1973':r'模概形与模形式的 $p$ 进性质',
'KatzMazur1985':'椭圆曲线的算术模空间',
'BlochKato1990':r'动机的 $L$ 函数与 Tamagawa 数',
'SkinnerWiles1999':'剩余可约表示与模形式',
'SkinnerWiles2001':'不可约剩余表示的近普通变形',
'Emerton2011':r'$p$ 进 Langlands 纲领中 $\mathrm{GL}_2/\mathbf Q$ 的局部--整体相容性',
'Mazur1989':'Galois 表示的变形',
'Emerton2011Families':r'$p$ 进模形式族（据 Hida、Coleman 和 Mazur 的工作）',
'NewtonThorne2023':'酉型自守 Galois 表示的伴随 Selmer 群',
'Allen2016':'极化自守 Galois 表示的变形与伴随 Selmer 群',
'Carayol1986':r'论与 Hilbert 模形式相关联的 $l$ 进表示',
'FM2':'素数 2 处的 Fontaine--Mazur 模性',
'Dim':'奇数级 2 进 Hecke 代数的维数',
'Conrad2007':'广义椭圆曲线的算术模空间',
'Venjakob2002':r'论 $p$ 进 Lie 群的 Iwasawa 代数的结构理论',
'Lazard1965':r'$p$ 进解析群',
'SchneiderTeitelbaum2002':'Banach 空间表示与 Iwasawa 理论',
'CohenOesterle1977':'模形式空间的维数',
'Ribet1977':'带副特征标（Nebentypus）的特征形式所附的 Galois 表示',
'Henniart2002':r'关于 GL$_2$ 的类型唯一性',
'ABPS2016':'深度与局部 Langlands 对应',
}
BOOKTITLES={
'FM1995':'椭圆曲线、模形式与 Fermat 大定理',
'Chenevier2014':'自守形式与 Galois 表示，第 1 卷',
'Colmez2010':r'$p$ 进群的 $p$ 进表示 II：$\mathrm{GL}_2(\mathbf Q_p)$ 的表示与 $(\varphi,\Gamma)$ 模',
'Katz1973':'单变量模函数 III',
'BlochKato1990':'Grothendieck 纪念文集，第 I 卷',
'Mazur1989':r'$\mathbb{Q}$ 上的 Galois 群',
'Emerton2011Families':'Bourbaki 研讨班，2009/2010 年卷，第 1012--1026 号报告',
'CohenOesterle1977':'单变量模函数 VI',
'Ribet1977':'单变量模函数 V',
'ABPS2016':'2013 年波恩研讨会：纪念 Friedrich Hirzebruch',
}
NOTES={
'FM1995':'香港，1993 年',
'Zhang2025':'预印本，arXiv:2412.06812v4，2025 年 7 月 22 日',
'PaskunasTung2021':'第 e80 号文章；所引定理的位置以 arXiv:2104.08948v2 为准',
'Chenevier2014':'本稿所引定理和命题的位置以 arXiv:0809.0415v2 为准',
'Emerton2011':'作者草稿，2011 年 3 月 23 日',
'Emerton2011Families':'第 1013 号报告',
'Henniart2002':r'载于 C. Breuil 和 A. M{\'e}zard 所著《模重数，以及 $\mathrm{GL}_2(\mathbf Z_p)$ 和 $\mathrm{Gal}(\overline{\mathbf Q}_p/\mathbf Q_p)$ 在 $\ell=p$ 时的表示》中的附录 A，第 205--310 页',
}
HOWPUBLISHED={'FM2':'OpenAI 数学发布预印本','Dim':'OpenAI 数学发布预印本'}
HEADER='% 原稿遵循 Apache-2.0 许可；本文件已作完整中文翻译与排版修改，2026-11-17。\n'

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def write(path,data):path.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
def field_end(s,start):
    assert s[start]=='{'
    depth=1;i=start+1
    while i<len(s):
        if s[i]=='\\':i+=2;continue
        if s[i]=='{':depth+=1
        elif s[i]=='}':
            depth-=1
            if depth==0:return i
        i+=1
    raise AssertionError('Unclosed bibliography field')

def main():
    source=SOURCE.read_text();starts=list(re.finditer(r'(?m)^@\w+\{([^,]+),',source))
    assert len(starts)==len(TITLES)==28 and set(m[1] for m in starts)==set(TITLES)
    changes=[]
    for index,entry in enumerate(starts):
        key=entry[1];end=starts[index+1].start() if index+1<len(starts) else len(source)
        chunk=source[entry.end():end]
        for match in re.finditer(r'(?m)^\s*(title|booktitle|note|howpublished)\s*=\s*',chunk):
            field=match[1];start=entry.end()+match.end();stop=field_end(source,start)
            original=source[start+1:stop]
            mapping={'title':TITLES,'booktitle':BOOKTITLES,'note':NOTES,'howpublished':HOWPUBLISHED}[field]
            chinese=mapping[key];tag='中文题名' if field in ('title','booktitle') else '中文'
            addition=' {〔'+tag+'：'+chinese+'〕}'
            if key == 'CohenOesterle1977' and field == 'booktitle':
                addition=addition.replace('VI〕', r'\mbox{VI〕}')
            if key == 'FM2' and field == 'howpublished':
                addition=addition.replace('预印本', r'\mbox{预印本}')
            changes.append({'key':key,'field':field,'start':start+1,'stop':stop,'original':original,'chinese':chinese,'addition':addition,'translated':original+addition})
    expected=Counter({'title':28,'booktitle':10,'note':7,'howpublished':2})
    assert Counter(row['field'] for row in changes)==expected
    target=source
    for row in sorted(changes,key=lambda row:row['start'],reverse=True):target=target[:row['start']]+row['translated']+target[row['stop']:]
    TARGET.write_text(HEADER+target)
    restored=target
    for row in reversed(changes):
        assert restored.count(row['translated'])==1,(row['key'],row['field'])
        restored=restored.replace(row['translated'],row['original'],1)
    assert restored==source
    math=re.compile(r'(?<!\\)\$(.*?)(?<!\\)\$',re.S)
    for row in changes:
        assert Counter(re.sub(r'\s+','',m) for m in math.findall(row['original']))==Counter(re.sub(r'\s+','',m) for m in math.findall(row['chinese'])),(row['key'],row['field'])
    report={'result':'pass','reference_entries':28,'bilingual_titles':28,'bilingual_booktitles':10,'translated_notes':7,'translated_howpublished':2,'translated_appendix_host_titles':1,'all_original_fields_exactly_restorable':True,'all_original_metadata_and_urls_preserved':True,'source_sha256':sha(SOURCE),'translated_sha256':sha(TARGET),'field_changes':changes,'retained_original_language':'Original titles, authors, journal/publisher/series metadata, notes, identifiers and URLs retained; Chinese equivalents added to all titles and prose notes.','scope':'Full translation of the 28-entry database, including uncited records; the PDF retains the source citation scope.'}
    write(QA/'reference_translation_audit.json',report)
    write(QA/'bibliography_field_check.json',{'result':'pass','fields':dict(expected),'exact_original_source_restored':True,'mathematics_in_all_original_and_translated_fields_equal':True})
    print(json.dumps({k:v for k,v in report.items() if k not in ('field_changes','retained_original_language','scope')},ensure_ascii=False))

if __name__=='__main__':main()

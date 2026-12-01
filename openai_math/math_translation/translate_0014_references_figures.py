#!/usr/bin/env python3
"""Apply explicit, reversible Chinese title and native-figure text translations."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent
SRC=ROOT/'original/0014/build'; DST=ROOT/'translated/0014'; QA=ROOT/'qa/0014'
HEADER='% Modified: Chinese translation and typesetting, 2026-11-16.\n% Original: OpenAI, https://github.com/openai/math; Apache-2.0.\n% 中文译稿：保留原文公式、标签与论证结构。\n'
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def apply(rel,changes,audit):
    original=(SRC/rel).read_text();value=original;rows=[]
    for old,new in changes:
        n=value.count(old);assert n>0,(rel,old)
        value=value.replace(old,new)
        rows.append({'original_fragment':old,'translated_fragment':new,'count':n})
    restored=value
    for row in reversed(rows):
        assert restored.count(row['translated_fragment'])==row['count'],row
        restored=restored.replace(row['translated_fragment'],row['original_fragment'])
    assert restored==original
    value=HEADER+value;(DST/rel).write_text(value)
    audit.append({'file':rel,'source_sha256':sha(original),'translation_sha256':sha(value),'exact_reverse_reproduces_source':True,'changes':rows})

def main():
    source=(SRC/'references.tex').read_text()
    # Titles occur as the only 18 emphasized groups: 17 works and one book title.
    spans=[];pos=0
    while True:
        m=re.search(r'\\emph\{',source[pos:])
        if not m:break
        start=pos+m.start();i=pos+m.end();inner=i;level=1
        while level:
            if source[i]=='{' and source[i-1]!='\\':level+=1
            elif source[i]=='}' and source[i-1]!='\\':level-=1
            i+=1
        spans.append((source[start:i],source[inner:i-1]));pos=i
    titles=[
        '有色辫群的上同调环',
        r'论结合子与 Grothendieck--Teichm\"uller 群 I',
        r'\(\mathbb{Z}\) 上的混合 Tate 动机',
        '按深度分次的动机多重泽塔值',
        '射影直线去掉三个点后的基本群',
        r'\(\mathbb Q\) 上的 Galois 群',
        r'论拟三角拟 Hopf 代数及一个与 \(\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})\) 紧密相关的群',
        '拟反射代数与分圆结合子',
        '多重多对数与混合 Tate 动机',
        r'分圆 Grothendieck--Teichm\"uller 群与动机 Galois 群',
        '迭代积分的洗牌、叠合及对偶关系的代数微分公式',
        '辫群的单值化表示与 Yang--Baxter 方程',
        'Lyndon 字、自由代数与洗牌',
        '线性化 KV 及 Deligne--Drinfeld 与 Broadhurst--Kreimer 猜想的数值计算',
        'Feynman 积分与超对数',
        '自由 Lie 代数',
        r'M.~Kontsevich 的图复形与 Grothendieck--Teichm\"uller Lie 代数',
        r'论 Grothendieck--Teichm\"uller Lie 代数中的自由生成元',
    ]
    assert len(spans)==len(titles)==18
    changes=[];title_rows=[]
    for i,((old,english),chinese) in enumerate(zip(spans,titles)):
        label='文集题名' if i==5 else '中文题名'
        new=old+'〔'+label+'：'+chinese+'〕'
        changes.append((old,new));title_rows.append({'original_title':english,'chinese_title':chinese,'kind':'booktitle' if i==5 else 'title'})
    changes += [('Russian original:','俄文原版：'),('Preprint version cited:','所引预印本版本：'),('Author-hosted text','作者提供的文本'),('Journal archive','期刊档案'),('preprint,','预印本，'),('Ph.D. thesis,','博士论文，'),('Updated version cited:','所引更新版本：'),('in \\emph{','载于 \\emph{')]
    # Keep the complete final term, annotation closer and its following comma together.
    # Both line-leading commas were observed on preliminary page 37.
    changes += [
        ('上同调环〕,',r'\mbox{上同调环〕,}'),
        ('多重泽塔值〕,',r'\mbox{多重泽塔值〕,}'),
    ]
    audit=[];apply('references.tex',changes,audit)
    (QA/'reference_translation_audit.json').write_text(json.dumps({'result':'pass','entries':17,'titles':17,'booktitles':1,'original_titles_retained':True,'title_translations':title_rows,'files':audit},ensure_ascii=False,indent=2)+'\n')
    figure_audit=[]
    apply('figures/deletion-block.tex',[
        ('A nonempty block and its boundaries','一个非空块及其边界'),
        ('letters in $\\{p,0\\}$','字母取自 $\\{p,0\\}$'),
        ('If the right $e$ is terminal,\\\\it may be removed.','若右侧的 $e$ 位于末端，\\\\则可将其删除。'),
        ('The left $e$ is still not terminal:\\\\it cannot be removed first.','左侧的 $e$ 仍不在末端：\\\\不能先删除它。'),
        ('any further deletions','任意后续删除'),
        ('The final surviving block letter, with $q\\in\\{e,w\\}$','块中最后存留的字母，其中 $q\\in\\{e,w\\}$'),
        ('$C$-weight: $1+1=0$','$C$-权值：$1+1=0$'),
        ('$B$-weight: $0+0=0$','$B$-权值：$0+0=0$'),
        ('''The obstruction in the second summand of the leading pentagon,
  after the minimal $A$-count forces every $e$ to be removed by an
  $A$-operation. Such an operation removes only a terminal $e$.
  While the displayed $p,0$ block is nonempty, its left boundary remains
  $e$; removing a terminal right boundary changes $e$ to $w$.
  With either right boundary, the final surviving $p$ or $0$ has deletion weight
  zero in $\\mathbb F_2$. Thus no nonzero deletion sequence empties the block.''',
        '''最小 $A$-计数迫使每个 $e$ 都由一次 $A$-操作删除之后，首项五边形方程第二个加项中的障碍。这样的操作只能删除位于末端的 $e$。只要图中的 $p,0$ 块非空，其左边界就仍为 $e$；删除位于末端的右边界，会将 $e$ 变为 $w$。无论右边界是哪一个，最后存留的 $p$ 或 $0$ 的删除权值在 $\\mathbb F_2$ 中都为零。因此，不存在将该块清空的非零删除序列。'''),
    ],figure_audit)
    apply('figures/reassociation.tex',[
        ('Label & Infinitesimal value & Label & Infinitesimal value','标记 & 无穷小取值 & 标记 & 无穷小取值'),
        ('''The five parenthesizations of four ordered leaves. Each arrow
  reassociates $((IJ)K)$ to $(I(JK))$, with the appropriate fixed subtrees
  inserted. The labels $p_1,\\ldots,p_5$ denote the infinitesimal values
  in the table, not the arrows themselves.
  The two paths $\\mathsf{A}\\to\\mathsf{D}\\to\\mathsf{E}$ and
  $\\mathsf{A}\\to\\mathsf{B}\\to\\mathsf{C}\\to\\mathsf{E}$ have the same unit
  arrow as composite. Their infinitesimal values add, yielding the pentagon
  identity.''',
        '''四个有序叶节点的五种加括号方式。每个箭头在插入适当固定子树后，将 $((IJ)K)$ 重结合为 $(I(JK))$。标记 $p_1,\\ldots,p_5$ 表示表中的无穷小取值，而非箭头本身。两条路径 $\\mathsf{A}\\to\\mathsf{D}\\to\\mathsf{E}$ 与 $\\mathsf{A}\\to\\mathsf{B}\\to\\mathsf{C}\\to\\mathsf{E}$ 的复合是同一个系数为一的箭头。它们的无穷小取值相加，给出五边形恒等式。'''),
    ],figure_audit)
    (QA/'native_figure_translation_audit.json').write_text(json.dumps({'result':'pass','editable_native_figures':2,'geometry_unchanged':True,'files':figure_audit},ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'bibliography_entries':17,'translated_titles':18,'editable_figures':2},ensure_ascii=False))
if __name__=='__main__':main()

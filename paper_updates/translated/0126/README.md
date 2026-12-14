# 重数分别为二和三、具有孤立奇点的环境同胚超曲面芽

OpenAI 著。原稿日期为 2026 年 9 月 24 日，英文题名为 *Ambiently homeomorphic isolated hypersurfaces of multiplicities two and three*。固定目录第 126 篇。

译出摘要、六节正文、证明路线图及附录 A。原文构造的环境复维数为某个能被八整除的有限整数，重数分别为二和三。区分环境同胚与函数芽的拓扑右等价。附录所引程序及显式整数关系随译稿提供，保留源文件字节。

文末收录原稿实际引用的 41 条文献，中文题名与原始著录并列。采用 ctexart、Fandol 和 Tectonic 0.17.0，首次编译需取得相应的宏包及字体。在本目录运行以下命令即可，书目由 references.tex 排入。

~~~sh
SOURCE_DATE_EPOCH=1790208000 tectonic -k --keep-logs main.tex
~~~

[上游固定底稿](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/Ambiently-homeomorphic-isolated-hypersurfaces-of-multiplicities-two-and-three-September-24-2026/paper.pdf) · [英文原件](../../original/0126/paper.pdf) · [中文 PDF](../../output/126_%E9%87%8D%E6%95%B0%E5%88%86%E5%88%AB%E4%B8%BA%E4%BA%8C%E5%92%8C%E4%B8%89%E3%80%81%E5%85%B7%E6%9C%89%E5%AD%A4%E7%AB%8B%E5%A5%87%E7%82%B9%E7%9A%84%E7%8E%AF%E5%A2%83%E5%90%8C%E8%83%9A%E8%B6%85%E6%9B%B2%E9%9D%A2%E8%8A%BD_%E4%B8%AD%E6%96%87%E5%85%A8%E8%AF%91.pdf) · [核对记录](../../qa/0126/release_review.json)

## 附录 A 的算术验证

在本目录执行以下两条命令即可独立复算。第一条以断言核对 896 列、867 个赋值行和模 1009 的增广秩 868。第二条直接逐行试除并核对 849 个非零整数系数给出的两个乘积恒等式。第一个程序第 7 行的注释说明，对于大于 1 的 x，fac[x] 是 x 的一个素因子。

~~~sh
python3 -I verification/support/supplied_finite_rank.py
python3 -I verification/validation/explicit_relation.py verification/support/explicit-relation.json result.json
~~~

[本次整数关系核验结果](../../qa/0126/explicit-relation-verification.json)。这两种计算只核验论文中的有限算术部分。

核对范围包括正文、公式、交叉引用、编号及排版。未独立证明原文的数学结论。

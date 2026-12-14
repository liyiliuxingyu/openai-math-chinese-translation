# 第 180 篇校读记录

[原稿清单](source_provenance.json)所列 21 个原始文件均已核对 Git 对象。英文共 70 页，含八节正文、附录 A–C、三幅 TikZ 图、数表、三段伪代码和验证程序及 33 条文献，无脚注。复编后使用 PyMuPDF 的 get_texttrace 逐页比对，排除字体子集前缀和负编号字形。142,914 个字形的字体名、编号和次序相同，起点坐标最大偏移约 0.286 点。

[逐段结构对照](structure.json)涵盖 373 个段块、1,926 个行内式、345 个展示式、143 个标签、291 处交叉引用及 58 处引文。各节另作交叉校读。中英文复编后，逐一核对 146 个标签编号（含三段伪代码）与 33 个文献编号。保留原始著录并补充中文题名。

[中文稿](../../output/180_zh.pdf)共 62 页，逐页查看渲染缩略图。放大检查第 20 页的矩阵与符号界表、第 24、30、50 页的三图，以及第 57–59 页的伪代码。第 30 页零点标注移到半径线右下侧，逐页像素比对仅此页有变化。45 个书签与目录页码一致。401 个链接的内部目标有效，外部目标集合与原稿一致（3 个不同地址）。未见溢出、缺字或未定义引用。合订本第 8559–8620 页，全书 8,620 页的文字、尺寸、链接和 5,602 个书签均经比对。

## 伪代码和有限计算

原始文件 08-arithmetic-verification.tex 包含附录 A 和 B，09-conditional-floor-verification.tex 对应附录 C。算法标签另有三项，来自 listings 的 label 选项。中英文复编后同为 1、2、3。附录 C 保留缩进和公式，中文化标题、说明及注释。结构脚本记录三段校读过的中英文伪代码各自的摘要。改动任一段都须重新核对。

依[原说明](../../original/0180/verification/README.md)在完整原稿的独立副本中使用 CPython 3.12.16 和 python-flint 0.9.0，断言开启。两次调用共用新建的输出目录，均返回 0。[结果摘要](certificate.json)包含程序、输入及本次输出文件的摘要。输出含运行时间，重新计算时应检查状态和计数。

~~~sh
python -m pip install -r verification/requirements.txt
python -B verification/arithmetic_bounds.py --output-dir build/verification-run
python -B verification/numeric_balls.py --output-dir build/verification-run
~~~

标量检查使用 512 位 Arb 球算术或精确整数及分数，所有标量断言通过。数值程序使用 256 位精度，完成 37,310 次 Bernstein 比较和 10 次尾界比较，完成数与预期相同。输入校验约束文件版本，程序自行编码数值公式。未执行附录 C 另列的向下舍入矩阵方案，未独立验证解析化归。

未独立验证数学证明，未编译与本文对应的 Lean 证明。

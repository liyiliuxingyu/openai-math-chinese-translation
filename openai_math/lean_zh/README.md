# OpenAI Math 的 Lean 中文注释副本

[浏览源码](lean/) · [各目录进度](PROGRESS.md) · [全部比较器入口](ENTRIES.md) · [论文与声明对照](BATCH-0001.md) · [逐文件校验记录](manifest.json) · [全库路径清单](paths.txt.gz)

底本为 [openai/math 的固定提交 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean)。全库共有 **235,903** 个 Lean 文件，其中 OAI 目录下 235,179 个，ComparatorChallenges 目录下 722 个，另有 OAI.lean 与 lakefile.lean。此处按源码路径分批提交，独立于论文正文的翻译进度。

## 进度

| 批次 | 本批范围 | 新增 Lean 文件 | 含中文译文的文件 | 翻译注释数 |
| --- | --- | ---: | ---: | ---: |
| [0001](BATCH-0001.md) | 第 712–748 篇及 VP 与 VNP 相关命题和证明入口、Lake 配置 | 101 | 90 | 814 |
| 0002 | [比较器目录](lean/ComparatorChallenges/)顶层剩余命题及配置 | 408 | 165 | 887 |
| 0003 | [OAI.lean](lean/OAI.lean) 及其余直接导入的模块 | 921 | 464 | 887 |
| 0004 | [CM 阿贝尔簇的 Hodge 猜想](lean/ComparatorChallenges/HodgeConjectureCMAbelianVarieties/)及配套模块 | 260 | 259 | 2,496 |
| 0005 | [比较器与成果清单](ENTRIES.md)引用的其余入口 | 99 | 56 | 177 |
| 0006 | [代数](lean/OAI/Algebra/)中的仿射消去、Auslander–Reiten 理论等模块 | 1,261 | 166 | 526 |
| 0007 | [DepthFive](lean/OAI/Algebra/DepthFive/) 的其余模块 | 197 | 193 | 1,067 |
| 0008 | [群环](lean/OAI/Algebra/GroupRing/)的其余模块 | 122 | 97 | 863 |
| 0009 | 域论、李理论、平行直线、幺半范畴策略及矩阵赋号的算术模块 | 113 | 16 | 46 |
| 0010 | [Finitistic](lean/OAI/Algebra/Finitistic/) 的其余模块 | 545 | 528 | 1,703 |
| [0011](batches/0011.json) | [阿贝尔概形](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Abelian/)的反对角线、基变换、特征标平均、整性和自同态环 | 6 | 6 | 16 |
| [0012](batches/0012.json) | [阿贝尔概形的映射刚性、群对象、乘积、结构层上同调界以及零截面处的规范化](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Abelian/) | 13 | 13 | 40 |
| [0013](batches/0013.json) | [无环消解、加法图像的多项式和加性层的 Čech 上同调比较](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 15 | 15 | 35 |
| [0014](batches/0014.json) | [加性函子与双积、伴随与标架、仿射基上的丰沛性与消没](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 15 | 15 | 33 |
| [0015](batches/0015.json) | [仿射坐标图、截面基、覆盖模与紧化](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/) | 20 | 20 | 49 |
| [0016](batches/0016.json) | [坐标代数、有限仿射覆盖、上同调与标架](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/) | 20 | 20 | 46 |
| [0017](batches/0017.json) | [标架、生成轨迹、理想层与关联条件](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/) | 20 | 20 | 49 |
| [0018](batches/0018.json) | [线丛、拟凝聚模、基变换与商坐标图](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/) | 20 | 20 | 47 |
| [0019](batches/0019.json) | [仿射基变换、拉回与直像](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/) | 20 | 20 | 40 |
| [0020](batches/0020.json) | [拟凝聚模、剩余域与概形图表的下降](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/) | 20 | 20 | 41 |
| [0021](batches/0021.json) | [光滑纤维、截面态射、茎与结构层基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/) | 20 | 20 | 43 |
| [0022](batches/0022.json) | [张量图表、Zariski 消失与仿射开集](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 48 |
| [0023](batches/0023.json) | [拟凝聚层、射影坐标与理想粘合](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 42 |
| [0024](batches/0024.json) | [代数谱、外积配对与丰沛性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 43 |
| [0025](batches/0025.json) | [丰沛线丛、上同调消没与平移商](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Ample/) | 20 | 20 | 61 |
| [0026](batches/0026.json) | [平移商、相伴素理想与平衡行列式](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0027](batches/0027.json) | [平衡标架坐标图、单项式代数与构型轨道](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0028](batches/0028.json) | [构型轨道、基变换、限制与局部化](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0029](batches/0029.json) | [求值、层化与双线性配对](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 45 |
| [0030](batches/0030.json) | [双线性层映射、上同调与群律参数](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 50 |
| [0031](batches/0031.json) | [有界复形、群对象与同态参数](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Bounded/) | 20 | 20 | 40 |
| [0032](batches/0032.json) | [Beal 与费马大定理入口](lean/ComparatorChallenges/) | 2 | 0 | 0 |
| [0033](batches/0033.json) | [幺半群同态、极化与模同构](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0034](batches/0034.json) | [模同构的分类映射、丛标架与射影截面](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0035](batches/0035.json) | [典范坐标截面、商嵌入、图像丛及其欧拉示性数](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0036](batches/0036.json) | [剩余域上同调、笛卡儿模型、基变换及开浸入](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0037](batches/0037.json) | [拉回的丰沛性、截面以及 Čech 复形的正合性与自然性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 52 |
| [0038](batches/0038.json) | [Čech 双复形、内射消解及余循环的茎](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Cech/) | 20 | 20 | 59 |
| [0039](batches/0039.json) | [层的 Čech 消解、余面映射与张量比较](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Cech/) | 20 | 20 | 53 |
| [0040](batches/0040.json) | [Čech 余循环的提升、元组链映射、左伴随与特征零情形](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 70 |
| [0041](batches/0041.json) | [特征零纤维、特征标投影、坐标图过渡与分子粘合](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 77 |
| [0042](batches/0042.json) | [Chow 改造、直像、图表下降和闭条件的表示](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0043](batches/0043.json) | [闭条件、笛卡儿嵌入、理想与环境基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Closed/) | 20 | 20 | 45 |
| [0044](batches/0044.json) | [闭子概形上的下降、射影有限性与闭族的基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 48 |
| [0045](batches/0045.json) | [闭族的粘合与重新嵌入、闭点、上链复形的支集与有限性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 50 |
| [0046](batches/0046.json) | [上链复形首项、上同调的支集与系数代数](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 47 |
| [0047](batches/0047.json) | [系数变换、模预层与截面的拉回和正向像](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Coefficient/) | 20 | 20 | 40 |
| [0048](batches/0048.json) | [截面基、张量映射与带系数 Čech 上同调](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 38 |
| [0049](batches/0049.json) | [带系数 Čech 复形的交替化、遗忘函子与线性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/CoefficientCech/) | 20 | 20 | 40 |
| [0050](batches/0050.json) | [上同调的有限性、闭下降与凝聚层](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 38 |
| [0051](batches/0051.json) | [凝聚层的扭转、上同调的比较与有向覆盖](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 41 |
| [0052](batches/0052.json) | [光滑模型、标架相容性及张量作用](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0053](batches/0053.json) | [补全、仿射模型与构型的转移](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0054](batches/0054.json) | [射影转移、连通族的刚性与常概形](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 44 |
| [0055](batches/0055.json) | [常群函子、标号同态及层的逆像](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 53 |
| [0056](batches/0056.json) | [常概形、凸分离与坐标 Čech 复形](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 51 |
| [0057](batches/0057.json) | [坐标图上的截面、齐次坐标比与互素整除](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 44 |
| [0058](batches/0058.json) | [分次表示、系数下降、行列式与图表的基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0059](batches/0059.json) | [图表的拉回、差线丛、微分理想与有向覆盖上的粘合](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 52 |
| [0060](batches/0060.json) | [有向覆盖上的庞加莱线丛下降、极化粘合及对偶的基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 84 |
| [0061](batches/0061.json) | [对偶阿贝尔概形、嵌入族与下降](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 71 |
| [0062](batches/0062.json) | [嵌入族的层条件、图像与保极化同构](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 70 |
| [0063](batches/0063.json) | [嵌入的拉回、空参数概形与自同态的作用](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 45 |
| [0064](batches/0064.json) | [平展性判据、图像丛偶次幂与正合对](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0065](batches/0065.json) | [Ext 的自然性与外张量积的截面](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 41 |
| [0066](batches/0066.json) | [外张量积丛、经中间基的分解与忠实平坦性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 44 |
| [0067](batches/0067.json) | [族同构层、态射与截面的对应及平移方块](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0068](batches/0068.json) | [五个新比较器入口](lean/ComparatorChallenges/)、乘法界、光滑性的茎判据 | 7 | 7 | 92 |
| [0069](batches/0069.json) | [六个证明入口](ENTRIES.md)，含前次更新中的 Beal 猜想两个入口 | 6 | 6 | 20 |
| [0070](batches/0070.json) | [族的群公理、开覆盖下降与纤维上的正合性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 47 |
| [0071](batches/0071.json) | [Picard 表示、外张量积上同调与几何丰沛性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 43 |
| [0072](batches/0072.json) | [域上纤维、标量扩张和有限仿射模型](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0073](batches/0073.json) | [有限代数的点、特征标、Čech 比较和有限同态参数](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0074](batches/0074.json) | [常值概形、族的有限次幂、平展核与平坦局部基](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 45 |
| [0075](batches/0075.json) | [平坦复形、局部截断、生成元高度界与同调正合列](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 51 |
| [0076](batches/0076.json) | [射影标架、双轴模型、模的 Ext 与秩的交错和](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 46 |
| [0077](batches/0077.json) | [有限乘积、投射模的截面、固有态射方程与张量下降](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0078](batches/0078.json) | [加权单项式、有限交图式、开浸入和重叠部分的下降](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0079](batches/0079.json) | [截面避开有限点集、第一象限全复形、Hilbert 参数与泛族的恢复](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 48 |
| [0080](batches/0080.json) | [固定维数 Hilbert 族、松层的 Čech 解消与平坦基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 46 |
| [0081](batches/0081.json) | [平坦模的核与基变换、态射下降、形式余积上求值的可加性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 43 |
| [0082](batches/0082.json) | [形式余积的遗忘函子、标架坐标与转移方程、正则比的拉回、截面的仿射延拓](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 63 |
| [0083](batches/0083.json) | [仿射局部化、线丛标架中的 Koszul 复形、代数的迹与自由元组链](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 55 |
| [0084](batches/0084.json) | [元组链同伦、短复形的高斯消元与生成商的分类态射](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 38 |
| [0085](batches/0085.json) | [生成次数上的商、Grassmann 浸入、平坦泛族及基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0086](batches/0086.json) | [泛族与基变换、生成截面、一般点附近的平凡化及纤维上同调](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 41 |
| [0087](batches/0087.json) | [Čech 复形与几何纤维上同调、满水平结构和族态射的基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 45 |
| [0088](batches/0088.json) | [几何基变换、极化、截面与整体函数的刚性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0089](batches/0089.json) | [整体截面、差同源的粘合与分次坐标求值](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 51 |
| [0090](batches/0090.json) | [分次理想重构、图像嵌入、Euler 系数与族的基变换](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0091](batches/0091.json) | [图像族的判别、平方丛生成性和极化增强结构的传递](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 43 |
| [0092](batches/0092.json) | [图像幂极化增强结构、轨迹与平移核](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 43 |
| [0093](batches/0093.json) | [万有截面、Grassmann 商坐标图、生成与关联条件](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 61 |
| [0094](batches/0094.json) | [Grassmann 坐标图的交叠与射影参数概形、群的基变换和 Hilbert 参数等价](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 83 |
| [0095](batches/0095.json) | [Hilbert 族的参数分类、基变换、光滑与维数开子集和满层结构的遗忘映射](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 40 |
| [0096](batches/0096.json) | [满层结构的唯一性、齐性 Picard 类与坐标图求值](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 66 |
| [0097](batches/0097.json) | [齐次坐标、乘法关联条件与齐性线丛](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 53 |
| [0098](batches/0098.json) | [齐性 Picard 层、齐次商与同调](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 48 |
| [0099](batches/0099.json) | [超平面截取、理想层粘合与幂等直和项](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 54 |
| [0100](batches/0100.json) | [内射分解、整数次齐次分量与整概形上的限制](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 41 |
| [0101](batches/0101.json) | [仿射族的转移、外因子上同调与分类映射的自然性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 43 |
| [0102](batches/0102.json) | [内蕴族的检验点、拉回和满水平结构恢复，模的下降与截面 Hilbert 多项式](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 42 |
| [0103](batches/0103.json) | [张量复形的同调、内蕴 Čech 复形与层上同调比较、求逆映射图像及同构的覆盖筛局部性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 57 |
| [0104](batches/0104.json) | [线丛同构、同源的核与极化类型、同构分解的轨迹](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 54 |
| [0105](batches/0105.json) | [同构分解、迭代基变换与张量幂、核的维数判据](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 48 |
| [0106](batches/0106.json) | [核的搬移、Koszul 复形、满水平结构与射影标架](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 45 |
| [0107](batches/0107.json) | [有序满水平结构的几何点、整体截面、群概形同态、水平结构的限制与标记纤维的标架](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 46 |
| [0108](batches/0108.json) | [满水平结构的开覆盖下降、参数基变换、保持判据和刚性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 62 |
| [0109](batches/0109.json) | [满水平结构的搬移、挠点平移及倍乘态射的次数与平展性](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 49 |
| [0110](batches/0110.json) | [倍乘态射的迹、单项式指标提升、线丛同构类与自同态](lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/) | 20 | 20 | 52 |

已纳入 **5,951** 个文件，其中 3,956 个含中文译文，共译 **14,136** 处注释。另有 229,952 个待处理。1,992 个原文件没有注释，按原样收录。3 个文件仅含须原样保留的内容。注释按出现次数计，行注释逐条计，整段块注释计一条。许可、署名、纯公式和新增的译本标记均不计作译文。

## 如何阅读

- [ComparatorChallenges](lean/ComparatorChallenges/) 存放供比较器使用的命题及其配置。命题中的 `sorry` 等占位符由上游保留。可从[总索引](ENTRIES.md)进入证明模块。
- [OAI.lean](lean/OAI.lean) 直接导入的 928 个模块、全部 463 份比较器配置引用的入口和[上游成果清单](lean/formalization.yaml)标出的 239 个声明文件均已收入。
- 文件路径、声明所在行号、标识符和证明脚本按底本保留。含译文的文件使用原有空行加注中文副本标记。无空行时，标记与已有行注释同行。原有许可和署名照录，见 [Apache 2.0 许可](lean/LICENSE) 和 [Hodge 项目的第三方归属声明](lean/ComparatorChallenges/HodgeConjectureCMAbelianVarieties/NOTICE)。
- 目前是逐批收入的源码副本，部分导入模块尚未收入。源文件核对不等于 Lean 内核验证。第 0011 批的[英文原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Abelian/)与副本已逐项核对 Git 对象、注释边界和非注释文本。该批 2 个模块已编译，4 个未验证，未运行 Comparator。
- 第 0012 批（2026-12-14）的 13 份[英文原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Abelian/)与中文副本已逐一核对 Git 对象、SHA-256、行数、注释边界和非注释文本。该批的 Schemes.lean 等 4 个模块已编译，其余 9 个模块未验证，未运行 Comparator。
- 第 0013 批（2026-12-14）的 15 份[英文原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)与中文副本已逐一核对 Git 对象、SHA-256、行数、注释边界和非注释文本。该批的 ComplexExtension.lean 已编译，其余 14 个模块未验证，未运行 Comparator。
- 第 0014 批（2026-12-14）。本批 15 份[英文原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)与中文副本已逐一核对 Git 对象、SHA-256、行数、注释边界和非注释文本。本批 4 个模块已编译，11 个未验证，未运行 Comparator。
- 第 0015 批（2026-12-14）保留 [20 份英文原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/)。本地已对全部 4,096 份副本复核上游对象、非注释文本和注释边界。入库时本批 20 份均未验证编译。本机只有 Lean 4.37.0-rc2，未使用它替代锁定版本。尚未运行 Comparator。下次从 `OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/CoordinateFiniteType.lean` 开始。
- 第 0016 批（2026-12-14）已将 [20 份英文原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/)及注释副本逐项比较，并核对全体 4,116 个文件与固定提交的 Git 对象。已通过 13 项单元测试。提交时新增 20 份均未验证编译，FactorThroughConstants 已加入固定环境编译目标，结果以对应提交的 Actions 为准。未运行 Comparator。下一项为同目录的 Frames.lean。
- 第 0017 批（2026-12-14）保留 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/)，共译 49 处注释。逐项比对 4,136 份副本及上游 Git 对象，另对照 109 份随库原件，13 项单元测试通过。本批所有模块均依赖其他上游模块，未纳入常规独立编译目标，20 份均未验证编译，未运行 Comparator。
- 第 0018 批（2026-12-14）保留 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/)，共翻译 47 处注释。已对 4,156 个文件比对上游 Git 对象和去除注释后的代码，另复核 129 份随库原件，13 项单元测试通过。本批 20 个文件均有上游模块依赖，未在锁定的 Lean 4.34.1 与 mathlib 环境下编译验证，未运行 Comparator。
- 第 0019 批（2026-12-14）保留 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/)，共翻译 40 处注释。全部 4,176 份副本均已与原始 Git 对象、去除注释后的代码逐项比对。复核 149 份随库原件，13 项单元测试通过。提交时本批 20 个文件均未在本地以固定版本编译，未运行 Comparator。将只需 mathlib 的 OverPullbackProperties 和 ProductProjections 加入逐次 CI，实际编译结果以对应提交的 Lean 作业为准。其余 18 个文件依赖其他上游模块，编译未验证。
- 第 0020 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/)，共翻译 41 处注释。全部 4,196 份副本均与上游 Git 对象逐项比对，去除注释后的代码相同。复查 169 份随库原件，13 项单元测试通过。本批 20 个文件提交时均未在本地按固定版本编译，未运行 Comparator。将只依赖 mathlib 的 RestrictionRingPushout 加入逐次 CI，实际编译结果以对应提交的 Lean 作业为准。其余 19 个模块编译未验证。
- 第 0021 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/)，共翻译 43 处注释。全部 4,216 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 189 份随库原件，13 项单元测试通过。提交时本批 20 份均未在本地用固定版本编译，未运行 Comparator。只依赖 mathlib 的 SmoothFiberAlgebra 已加入逐次 CI，实际编译结果见对应提交的 Lean 作业。本批其余 19 个模块编译未验证。
- 第 0022 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，共翻译 48 处注释。全部 4,236 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 209 份随库原件，13 项单元测试通过。提交时本批 20 份均未在本地用固定版本编译，未运行 Comparator。仅依赖 mathlib 的 TestGluing 已加入逐次 CI，实际编译结果见该提交的 Lean 作业。本批其余 19 个模块编译未验证。
- 第 0023 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，共翻译 42 处注释。全部 4,256 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 229 份随库原件，13 项单元测试通过。提交时本批 20 份均未在本地用固定版本编译，未运行 Comparator。仅依赖 mathlib 的 ResidueDetection 已加入逐次 CI，实际编译结果见该提交的 Lean 作业。本批其余 19 个模块编译未验证。
- 第 0024 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，共翻译 43 处注释。全部 4,276 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 249 份随库原件，13 项单元测试通过。提交时本批 20 份均未在本地用固定版本编译，未运行 Comparator。仅依赖 mathlib 的 AlgebraTensorFunctor、AlgebraicallyClosedConstants、AlternatingConeSums 已加入逐次 CI，实际编译结果见该提交的 Lean 作业。本批其余 17 个模块编译未验证。
- 第 0025 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Ample/)，共翻译 61 处注释。全部 4,296 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 269 份随库原件，13 项单元测试通过。本批 20 份均依赖其他 OAI 模块，未在本地用锁定环境编译，未运行 Comparator。
- 第 0026 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，共翻译 40 处注释。全部 4,316 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 289 份随库原件，13 项单元测试通过。本批 20 份未在本地用固定版本编译，未运行 Comparator。已把只依赖 mathlib 的 AssociatedPrimeScalarInjectivity、AugmentedComplexZeroComparison、AuxiliaryLevelFrameBounds 加入 CI。以实际作业为准，其余 17 份未验证。
- 第 0027 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，共翻译 40 处注释。全部 4,336 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 309 份随库原件，13 项单元测试通过。本批均依赖其他 OAI 模块，20 份的固定版本编译均未验证，未运行 Comparator。
- 第 0028 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，共翻译 40 处注释。全部 4,356 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 329 份随库原件，13 项单元测试通过。本批均依赖其他 OAI 模块，20 份的固定版本编译均未验证，未运行 Comparator。
- 第 0029 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，共翻译 45 处注释。全部 4,376 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 349 份随库原件，13 项单元测试通过。新增两个基坐标模块和前批 TestGluingRecognition 为 CI 编译目标。固定版本编译实测见下，未运行 Comparator。
- 第 0030 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，共翻译 50 处注释。全部 4,396 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 369 份随库原件，13 项单元测试通过。新增 Bounded/CountSelection 为 CI 编译目标。固定版本编译实测见下，未运行 Comparator。
- 第 0031 批（2026-12-15）存有 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Bounded/)，共翻译 40 处注释。全部 4,416 份副本与上游 Git 对象逐项比对，去除注释后的代码相同。复查 389 份随库原件，13 项单元测试通过。缺少尚未收入的项目内依赖，20 份均未编译，未运行 Comparator。
- 第 0032 批（2026-12-16）随[上游更新](upstream-2026-12-16.json)补录两个只有许可头的挑战入口，保留上游的 sorry，未作证明验证。661 个新增文件已加入路径清单。8 个修订文件中的 5 个已有译稿，在新源码中重新放入原有译注并翻译修订内容。原件与修订摘要另存，另 3 个随全库待译。其余文件继续保留首次翻译时的版本标记，均与新底本核对 Git 对象。修订的 5 份和新增的 2 份均未编译。
- 第 0033 批（2026-12-16）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。对照全部 4,438 份副本和新底本，非注释代码相同。核对 411 份第 0011–0033 批存档并通过 13 项单元测试。该批 20 份缺少尚未收入的项目内依赖，未编译，未运行 Comparator。接续点为 HilbertConstruction/BoundedModuli/ClassifyingMap.lean。
- 第 0034 批（2026-12-16）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。全库 4,458 份副本已与上游核对非注释代码，431 份批次原件及 13 项单元测试均通过。本批项目内依赖尚不齐全，20 份均未编译，未运行 Comparator。下次从 HilbertConstruction/Canonical/ProjectiveSections.lean 开始。
- 第 0035 批（2026-12-18）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。全库 4,478 份副本已与上游核对非注释代码，451 份批次原件及 13 项单元测试均通过。未找到依赖已齐备的新编译目标。本批 20 份均未编译，未运行 Comparator。下次从 HilbertConstruction/CanonicalGraph/ResidueCohomology.lean 开始。
- 第 0036 批（2026-12-18）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。已对照上游检查 4,498 份副本，核对 471 份批次原件和 13 项单元测试。新增 5 个 Cartesian 模块作为常规 CI 目标。本地未编译这 20 份文件，CI 实测见下，未运行 Comparator。下次从 Cartesian/PullbackAmpleness.lean 开始。
- 第 0037 批（2026-12-18）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 52 处译注。已对照上游检查 4,518 份副本，另核对 491 份批次原件。保留了本批两处署名及许可头，另附译文。Cartesian/Sections 已加入常规编译目标。入库前本批 20 份均未编译，未运行 Comparator。下次从 Cech/GlobalAugmentationNaturality.lean 开始。
- 第 0038 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Cech/)，新增 59 处译注。对照上游核对 4,538 份副本及 511 份批次原件，15 项测试通过。两处许可及署名保留原文，中文对照另列。该批 20 份均未编译。未运行 Comparator。下次从 Cech/SheafAugmentation.lean 开始。
- 第 0039 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Cech/)，新增 53 处译注。对照上游检查 4,558 份副本，核对 531 份批次原件，15 项测试通过。本批 20 份编译均未验证，未运行 Comparator。下次从 Cech/ZeroCycleLifting.lean 开始。
- 第 0040 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 70 处译注。7 处许可头另列对照。4,578 份副本与上游 Git 对象逐一比对，551 份批次原件及 15 项测试通过。常规 CI 新增 ChangeOfLeftAdjoint，提交时本批 20 份均未验证编译，未运行 Comparator。下次从 CharZeroFibers.lean 开始。
- 第 0041 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 77 处译注。核对 4,598 份副本与相应的上游 Git 对象，另核对 571 份批次原件。15 项测试通过。本批各目标在中文副本目录内尚未具备完整的依赖，20 份编译均未验证，未运行 Comparator。下次从 Chow/AmplePowerSectionsFinite.lean 开始。
- 第 0042 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 4,618 份副本与上游 Git 对象，另核对 591 份批次原件。15 项测试通过。常规 CI 加入 Closed/ConditionIdeals，其余 19 份在译库内尚缺依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Closed/ConditionRepresentation.lean 开始。
- 第 0043 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Closed/)，新增 45 处译注。核对 4,638 份副本与上游 Git 对象，另核对 611 份批次原件。15 项测试通过。常规 CI 新增 Closed 目录中的 5 个目标，其余 15 份在译库内尚缺依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Closed/ModuleDescent.lean 开始。
- 第 0044 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 48 处译注。核对 4,658 份副本与上游 Git 对象，另核对 631 份批次原件。15 项测试通过。常规 CI 新增 Closed/SubsetDimensionDrop.lean，其余 19 份在译库内尚缺依赖。提交时本批均未验证编译，未运行 Comparator。下次从 ClosedFamily/Gluing.lean 开始。
- 第 0045 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 50 处译注。核对 4,678 份副本与上游 Git 对象，另核对 651 份批次原件。15 项测试通过。常规 CI 新增本批的 ClosedRationalPoints、ClosedFppfCovers、Cochain/AcyclicSideComparison 和此前缺依赖的 Additive/CochainProducts。本批其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Cochain/FiniteModel.lean 开始。
- 第 0046 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 47 处译注。核对 4,698 份副本与上游 Git 对象，另核对 671 份批次原件。15 项测试通过。本批 8 份加入常规 CI，另外 12 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Coefficient/FamilyComposition.lean 开始。
- 第 0047 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Coefficient/)，新增 40 处译注。核对 4,718 份副本与上游 Git 对象，另核对 691 份批次原件。15 项测试通过。本批 20 份均尚缺译库内依赖，未验证编译，未运行 Comparator。下次从 Coefficient/PushforwardStructureComparison.lean 开始。
- 第 0048 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 38 处译注。核对 4,738 份副本与上游 Git 对象，另核对 711 份批次原件。15 项测试通过。新增 TensorMaps 和 TensorScalarCompatibility 两个常规编译目标，另 18 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 CoefficientCech/AlternatingExtension.lean 开始。
- 第 0049 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/CoefficientCech/)，新增 40 处译注。核对 4,758 份副本与上游 Git 对象，另核对 731 份批次原件。15 项测试通过。本批 20 份尚缺译库内依赖，均未验证编译，未运行 Comparator。下次从 CoefficientCech/ZariskiLinearity.lean 开始。
- 第 0050 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 38 处译注。核对 4,778 份副本与上游 Git 对象，另核对 751 份批次原件。15 项测试通过。本批 20 份尚缺译库内依赖，均未验证编译，未运行 Comparator。下次从 Coherent/OpenComparisonSpan.lean 开始。
- 第 0051 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 41 处译注。核对 4,798 份副本与上游 Git 对象，另核对 771 份批次原件。15 项测试通过。新增本批 ColimitDirectedCover 和第 0036 批中依赖它的 Cartesian/DiagramGluing 两个常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Common/OpenCover.lean 开始。
- 第 0052 批（2026-12-19）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 4,818 份副本与上游 Git 对象，另核对 791 份批次原件。15 项测试通过。新增本批 Common/PullbackRecoveryIso、CompatibleScalarTensorMap、CompatibleTensorScalarAction 和第 0028 批中依赖前者的 Base/ChangedComparisonIso 四个常规编译目标。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 CompletionCokernelEq.lean 开始。
- 第 0053 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 4,838 份副本与上游 Git 对象，另核对 811 份批次原件。15 项测试通过。新增本批 ComplexGaussian、ComponentwiseClosedDimensionDrop 和 CompositeParameterPoints 三个常规编译目标。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Configuration/ProjectiveTransport.lean 开始。
- 第 0054 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 44 处译注。核对 4,858 份副本与上游 Git 对象，另核对 831 份批次原件。15 项测试通过。新增本批 ArtinianReduced、IntegralAlgebra 作为常规编译目标。其余 18 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Constant/CharacterSheafSections.lean 开始。
- 第 0055 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 53 处译注。核对 4,878 份副本与上游 Git 对象，另核对 851 份批次原件。15 项测试通过。新增本批 GroupMaps、GroupIsomorphisms、SheafInverseImage、InverseImageCoherence 作为常规编译目标。补入依赖现已齐备的第 0014 批 Additive/SheafInverseImageComposition。其余 16 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 ConstantScheme/Iff.lean 开始。
- 第 0056 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 51 处译注。核对 4,898 份副本与上游 Git 对象，另核对 871 份批次原件。15 项测试通过。新增本批 Iff、Morphisms、Product、Translations、ConvexSeparation、ConvexPositiveFunctionalInterior 作为常规编译目标。另补入第 0054 批 Constant/BaseChange 以及第 0055 批 ConstantScheme/GlobalFunctions、ConstantScheme/FunctionCoordinates，三者的依赖现已齐备。其余 14 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Coordinate/ChartSectionExtension.lean 开始。
- 第 0057 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 44 处译注。核对 4,918 份副本与上游 Git 对象，另核对 891 份批次原件。15 项测试通过。新增本批 CoprimeIntegerModuleDivision 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 DegreeGeneratedRelations.lean 开始。
- 第 0058 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 4,938 份副本与上游 Git 对象，另核对 911 份批次原件。15 项测试通过。新增本批 DenseCoefficientRanks、DiagramBaseChangeComposition 作为常规编译目标。其余 18 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 DiagramGluedIsomorphisms.lean 开始。
- 第 0059 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 52 处译注。核对 4,958 份副本与上游 Git 对象，另核对 931 份批次原件。15 项测试通过。新增本批 DifferentialCoefficientIdeal、DifferentialIdealPointSupport、OpenRefinement 作为常规编译目标。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Directed/PoincareDualData.lean 开始。
- 第 0060 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 84 处译注。核对 4,978 份副本与上游 Git 对象，另核对 951 份批次原件。15 项测试通过。新增本批 DominantOpen 作为常规编译目标。补入依赖现已齐备的第 0058 批 DenseOpen。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Dual/CoordinateTransform.lean 开始。
- 第 0061 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 71 处译注。核对 4,998 份副本与上游 Git 对象，另核对 971 份批次原件。15 项测试通过。新增本批 CoordinateTransform、EffectiveEpiFunctionDescent 作为常规编译目标。其余 18 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Embedded/FamilyKernelRecovery.lean 开始。
- 第 0062 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 70 处译注。核对 5,018 份副本与上游 Git 对象，另核对 991 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 Embedded/PullbackComposition.lean 开始。
- 第 0063 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 45 处译注。核对 5,038 份副本与上游 Git 对象，另核对 1011 份批次原件。15 项测试通过。新增本批 EndomorphismOrbitPolynomial、EndomorphismPointAction、EndomorphismUnits、EpimorphicCoproductFamilies 作为常规编译目标。另补入依赖现已齐备的第 0052 批 CommutingDifferenceAnnihilation。其余 16 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 EqualBasePullbackProjections.lean 开始。
- 第 0064 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,058 份副本与上游 Git 对象，另核对 1031 份批次原件。15 项测试通过。新增本批 EqualizerFiberLocus、EquifiberedOverDiagrams、EquivalenceRightAdjointCommutation、EtaleCotangentCriterion、EtaleDomainReduced、ExactKernelPair、EqualDimensionEtaleAlgebras 作为常规编译目标。补入依赖现已齐备的第 0054 批 Connected/FiberEquality 和第 0059 批 DifferentialCoordinatesEtale、DimensionEtaleRingMaps。其余 13 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 ExpandingLineBundleCohomology.lean 开始。
- 第 0065 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 41 处译注。核对 5,078 份副本与上游 Git 对象，另核对 1051 份批次原件。15 项测试通过。新增本批 ExtExactFunctorNaturality、ExtExactFunctorComposition、ExtCohomologyTransport 作为常规编译目标。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 External/TensorBaseChange.lean 开始。
- 第 0066 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 44 处译注。核对 5,098 份副本与上游 Git 对象，另核对 1071 份批次原件。15 项测试通过。新增本批 FactoredBaseRecovery、FaithfulScalarExactness、FaithfullyFlatTensorEpi 作为常规编译目标。另补入依赖现已齐备的第 0036 批 Cartesian/BaseChangeMap、Cartesian/BaseChangeNaturality。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Family/FramedSectionEvaluation.lean 开始。
- 第 0067 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,118 份副本与上游 Git 对象，另核对 1091 份批次原件。15 项测试通过。新增本批 SectionRestriction 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 FamilyGroup/BaseChangeEquations.lean 开始。
- 第 0068 批（2026-12-20）按[上游更新记录](upstream-2026-12-20.json)换至 25d68c0。新增 23,600 个 Lean 路径，修订 28 个。新收录的 7 份中包括 5 份比较器命题、MultiplicationBounds 和此前待处理的修订稿 SmoothStalkCriterion。另将已经收录的 3 份修订稿同步到新版本，在 Lake 配置中增加 1 处译注，在[旧版目录](editions/d8a83e95f278/)保留新旧比对所需的 3 对旧原件和旧译注。第 0021 批的两条旧记录仍核对当时的文件。剩余 24 个修订路径尚未翻译。当前版逐一核对 5,125 份 Lean 副本与上游对象。下次从 FamilyGroup/BaseChangeEquations.lean 开始。
- 第 0068 批提交时尚未编译。常规目标增加本批的 MultiplicationBounds、SmoothStalkCriterion 和第 0021 批的新版 SmoothFiberCriterion，同时重验新版 SmoothFiberAlgebra。另有本批 5 份命题及修订的 Lake 配置不在常规编译范围内。未运行 Comparator。五份配套 JSON 直接复制，纯公式 id × Spec σ 两处原样保留。ShaAV 和 ShaFiniteness 的 Mathlib 署名在相应代码中保留原文并附译文。
- 第 0069 批（2026-12-20）核对了 463 份比较器配置，补齐所指的 6 个证明入口，含 4 个此次新增的模块和 2 个前一次更新中的模块。核对 5,131 份副本与上游对象，另核对 1,104 份批次原件和三个修订路径的两代文件。6 份入口尚未编译，未运行 Comparator。继续从 FamilyGroup/BaseChangeEquations.lean 开始。
- 第 0070 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 47 处译注。核对 5,151 份副本与上游 Git 对象，另核对 1124 份批次原件。15 项测试通过。新增本批 FiberFlatCriterion、FiberScalar 作为常规编译目标。其余 18 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Field/BoundPicardComparison.lean 开始。
- 第 0071 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 43 处译注。核对 5,171 份副本与上游 Git 对象，另核对 1144 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 Field/GlobalFunctionDimension.lean 开始。
- 第 0072 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,191 份副本与上游 Git 对象，另核对 1164 份批次原件。15 项测试通过。新增本批 PointAffine 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Finite/AlgebraPointRank.lean 开始。
- 第 0073 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,211 份副本与上游 Git 对象，另核对 1184 份批次原件。15 项测试通过。新增本批 AlgebraPointRank、CechFunctorComparison、CharacterBasis、ClosedConnectedImages、CochainTruncation、CoefficientUpperBounds、CechFunctorNaturality 作为常规编译目标。同时补入早前依赖已齐的 CharacterAlgebraBasis、CharacterOrthogonality、CharacterWeightedOperators、CharacterSums、CharacterAverageSum、CharacterAverageIdempotents。其余 13 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Finite/ConstantMonoidIsoRepresentation.lean 开始。
- 第 0074 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 45 处译注。核对 5,231 份副本与上游 Git 对象，另核对 1204 份批次原件。15 项测试通过。新增本批 CoordinateFrameSelection、CoproductSections、DimensionalPositiveInterior、FlatAffineSectionRank、FlatAlgebraLocalBasis、CoproductCoordinates、CoproductSectionIsomorphism 作为常规编译目标。同时补入早前依赖已齐的 FunctorFiniteCoproducts、FunctorZeroCoproducts、FunctorBiproductDimension。其余 13 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Finite/FlatClosedPointCohomology.lean 开始。
- 第 0075 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 51 处译注，另附 3 种新增许可头的译文。核对 5,251 份副本与上游 Git 对象，另核对 1224 份批次原件。15 项测试通过。新增本批 GeneratorHeightBound 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Finite/IndexedProjectiveFrames.lean 开始。
- 第 0076 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 46 处译注。核对 5,271 份副本与上游 Git 对象，另核对 1244 份批次原件。15 项测试通过。新增本批 LocalizationAnnihilation、OpenConditions、OrderPrimeReduction、PresentationCancellation、PresentationGenericFreeness、Presentations、ProjectiveEulerFunction、ModuleSupportAnnihilation 作为常规编译目标。同时补入早前依赖已齐的 AnnihilatorLocalization。其余 12 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Finite/ProjectiveProducts.lean 开始。
- 第 0077 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,291 份副本与上游 Git 对象，另核对 1264 份批次原件。15 项测试通过。新增本批 ProperProducts、RetractCopies、SubalgebraGeneratorLifts、TensorCoefficients、TensorProducts、TypeParameterNoetherian 作为常规编译目标。同时补入早前依赖已齐的 DependentTensorCoefficients。其余 14 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Finite/WeightedDegreeMonomials.lean 开始。
- 第 0078 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,311 份副本与上游 Git 对象，另核对 1284 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 FinitePointSectionAvoidance.lean 开始。
- 第 0079 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 48 处译注。核对 5,331 份副本与上游 Git 对象，另核对 1304 份批次原件。15 项测试通过。新增本批 FirstQuadrantTotalSigns、FirstQuadrantTotalCoordinates 作为常规编译目标。其余 18 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 LevelParameters.lean 开始。
- 第 0080 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 46 处译注。核对 5,351 份副本与上游 Git 对象，另核对 1324 份批次原件。15 项测试通过。新增本批 AlgebraMapDescent 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 CokernelKernelBaseChange.lean 开始。
- 第 0081 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 43 处译注。核对 5,371 份副本与上游 Git 对象，另核对 1344 份批次原件。15 项测试通过。新增本批 Kernel、MapRangeCriterion、MorphismDescent、PrincipalCoverDescent、QuotientRankDetection、FlatRankOneDescent、FormalCoproductEvaluationAdditive、TensorIsoDescent、LocalizationModels 作为常规编译目标。同时补入早前依赖已齐的 FlatTensorHomDescent、FreeCokernel、RankOneLocalBasis、CokernelCompletion、CompletionCokernelEq。其余 11 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 FormalCoproductForget.lean 开始。
- 第 0082 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 63 处译注。核对 5,391 份副本与上游 Git 对象，另核对 1364 份批次原件。15 项测试通过。新增本批 FourNaturalitySquares 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 AffineLocalization.lean 开始。
- 第 0083 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 55 处译注。核对 5,411 份副本与上游 Git 对象，另核对 1384 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 TupleHomotopyIdentity.lean 开始。
- 第 0084 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 38 处译注。核对 5,431 份副本与上游 Git 对象，另核对 1404 份批次原件。15 项测试通过。新增本批 GaussianCokernel、AlgebraRationalPointIdeal、GaussianContraction、GaussianShortComplex、GaussianIncomingComplex 作为常规编译目标。其余 15 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 DegreeDetermination.lean 开始。
- 第 0085 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,451 份副本与上游 Git 对象，另核对 1424 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 Generated/PullbackAmbient.lean 开始。
- 第 0086 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 41 处译注。核对 5,471 份副本与上游 Git 对象，另核对 1444 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 CechTensorComparison.lean 开始。
- 第 0087 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 45 处译注。核对 5,491 份副本与上游 Git 对象，另核对 1464 份批次原件。15 项测试通过。新增本批 ConnectednessFieldTests 作为常规编译目标。同时补入早前依赖已齐的 OpenGluing。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 PointedBaseChange.lean 开始。
- 第 0088 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,511 份副本与上游 Git 对象，另核对 1484 份批次原件。15 项测试通过。新增本批 FunctionsConnectedness 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 PullbackFromCharts.lean 开始。
- 第 0089 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 51 处译注。核对 5,531 份副本与上游 Git 对象，另核对 1504 份批次原件。15 项测试通过。新增本批 PullbackFromCharts 作为常规编译目标。同时补入早前依赖已齐的 DiagramGlobalRecovery。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 GradedIdealReconstruction.lean 开始。
- 第 0090 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,551 份副本与上游 Git 对象，另核对 1524 份批次原件。15 项测试通过。新增本批 EmbeddingNumerics 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 FamilyRecognition.lean 开始。
- 第 0091 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 43 处译注。核对 5,571 份副本与上游 Git 对象，另核对 1544 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 EnhancementNormalization.lean 开始。
- 第 0092 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 43 处译注。核对 5,591 份副本与上游 Git 对象，另核对 1564 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 UniversalSections.lean 开始。
- 第 0093 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 61 处译注。核对 5,611 份副本与上游 Git 对象，另核对 1584 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 IncidenceUniversality.lean 开始。
- 第 0094 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 83 处译注。核对 5,631 份副本与上游 Git 对象，另核对 1604 份批次原件。15 项测试通过。新增本批 GroupBaseChangePoints、GroupIsomorphismData、GroupPullbackComposition 作为常规编译目标。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 ClassificationTransport.lean 开始。
- 第 0095 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 40 处译注。核对 5,651 份副本与上游 Git 对象，另核对 1624 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 MarkedUniqueness.lean 开始。
- 第 0096 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 66 处译注。核对 5,671 份副本与上游 Git 对象，另核对 1644 份批次原件。15 项测试通过。新增本批 AwayEvaluation、ClosedPointIrreducibility、ChartEvaluationComposition、ChartEvaluationEquality、ChartOverlapEvaluation 作为常规编译目标。其余 15 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 ComponentMultiplication.lean 开始。
- 第 0097 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 53 处译注。核对 5,691 份副本与上游 Git 对象，另核对 1664 份批次原件。15 项测试通过。新增本批 Coordinates、MultiplicationMatrices、ComponentMultiplication、IdealIncidence 作为常规编译目标。同时补入早前依赖已齐的 HomogeneousQuotients、DegreewiseRelations、GradedIdealReconstruction、GradedRelations。其余 16 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Picard.lean 开始。
- 第 0098 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 48 处译注。核对 5,711 份副本与上游 Git 对象，另核对 1684 份批次原件。15 项测试通过。新增本批 SubalgebraChartEmbedding、HomologyInjective、HomologySpecifiedCycles 作为常规编译目标。同时补入早前依赖已齐的 ChartCrossMultiplication、ChartEndomorphismIdentity。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 HomotopyBoundaryDetection.lean 开始。
- 第 0099 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 54 处译注。核对 5,731 份副本与上游 Git 对象，另核对 1704 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 InjectiveOpenSectionsCohomology.lean 开始。
- 第 0100 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 41 处译注。核对 5,751 份副本与上游 Git 对象，另核对 1724 份批次原件。15 项测试通过。新增本批 IntegralClosedSupport、IntegralFinite、IntegralScheme、InteriorPositiveCoefficientRelation 作为常规编译目标。其余 16 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Intrinsic/AffineFamilyTransport.lean 开始。
- 第 0101 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 43 处译注。核对 5,771 份副本与上游 Git 对象，另核对 1744 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 Intrinsic/FamilyOperationData.lean 开始。
- 第 0102 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 42 处译注。核对 5,791 份副本与上游 Git 对象，另核对 1764 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 Intrinsic/TensorHomologyComparison.lean 开始。
- 第 0103 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 57 处译注。核对 5,811 份副本与上游 Git 对象，另核对 1784 份批次原件。15 项测试通过。新增本批 Cochains、InverseModelFactorization、Cofaces、Differential 作为常规编译目标。同时补入早前依赖已齐的 Isomorphism。其余 16 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 IsoIdentityBaseChange.lean 开始。
- 第 0104 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 54 处译注。核对 5,831 份副本与上游 Git 对象，另核对 1804 份批次原件。15 项测试通过。新增本批 IsoTransportConjugation、Isogenies、FamilyTransport、TargetTransport 作为常规编译目标。其余 16 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 IsomorphicFactorizationRepresentation.lean 开始。
- 第 0105 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 48 处译注。核对 5,851 份副本与上游 Git 对象，另核对 1824 份批次原件。15 项测试通过。新增本批 PullbackMapEquality、PullbackRecoveryIso、KernelDimensionCriterion 作为常规编译目标。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 KernelTransportEquiv.lean 开始。
- 第 0106 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 45 处译注。核对 5,871 份副本与上游 Git 对象，另核对 1844 份批次原件。15 项测试通过。新增本批 KernelTransportEquiv、BaseChange、Data 作为常规编译目标。同时补入早前依赖已齐的 CompletionTensor、BaseChange。其余 17 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Level/FiniteIndexedFrame.lean 开始。
- 第 0107 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 46 处译注。核对 5,891 份副本与上游 Git 对象，另核对 1864 份批次原件。15 项测试通过。新增本批 LabelEnumeration 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Level/OpenDescent.lean 开始。
- 第 0108 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 62 处译注。核对 5,911 份副本与上游 Git 对象，另核对 1884 份批次原件。15 项测试通过。新增本批 PrimeDepth 作为常规编译目标。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 Level/SplitSelfPullback.lean 开始。
- 第 0109 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 49 处译注。核对 5,931 份副本与上游 Git 对象，另核对 1904 份批次原件。15 项测试通过。本批尚缺译库内依赖，未增加常规编译目标。提交时本批均未验证编译，未运行 Comparator。下次从 LevelMultiplication/LineTrace.lean 开始。
- 第 0110 批（2026-12-20）归档 [20 份原件](original/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/)，新增 52 处译注。核对 5,951 份副本与上游 Git 对象，另核对 1924 份批次原件。15 项测试通过。新增本批 Bundles 作为常规编译目标。同时补入早前依赖已齐的 FamilyMapSquare、SectionCover、PointSectionNontrivial、FreeSheafSections、RingModulePresheaf、IdempotentSheafSummands、ModulePresheaf、IdempotentSheafSectionRanges、AlgebraPresheaf、GlobalSectionsFunctor、ModulePresheafFunctor、TensorPairwiseLimits、AlgebraSectionModules、GlobalSectionsPushforward、PresheafAdditive、PullbackSectionMap、SectionEvaluation、CoverTensorComparison、ModuleSectionIdentity、StructureModuleComparison。其余 19 份尚缺译库内依赖。提交时本批均未验证编译，未运行 Comparator。下次从 LineBundle/EndRing.lean 开始。

## 编译实测

[2026-12-20 周检记录](validation/weekly-2026-12-20.json)对应[完整依赖作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50550722503/job/155979028730)。当时的译库为 0f9e748，上游为 d8a83e9。核对了 5,018 份副本，锁定 Lean 4.34.1 和 mathlib 的 d13f23b。把副本覆盖到上游源码后，Lake 成功构建第 0060–0062 批的全部 60 个目标。另有 748 个译库依赖模块有明确的 Built 日志，逐文件 SHA-256 经当时提交复核。14,992 是作业数，不能当作译库编译通过数。未运行 Comparator。

在第 0070 批入库时按文件路径及中文副本 SHA-256 汇总，常规作业覆盖 121 份现版，周检覆盖 806 份现版，两者重合 90 份，合计 837 份。另有 4,314 份在已归档的锁定环境作业中未验证。周检中的两个 SmoothFiber 旧版另计，对应新版已由常规作业重编。以下各单次记录保留各自的原始范围。最新汇总用 `python compilation.py` 查看，加 `--paths` 可列出所有已验证和未验证的相对路径。


2026 年 12 月 14 日的 [Actions 作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49259590562/job/151549897370) 在锁定的 Lean 4.34.1、mathlib 和 Linux 环境下分别编译了 RootAlias.lean、Schemes.lean 和 ComplexExtension.lean。[逐文件摘要、工具链及提交](validation/0013.json)可用于复核。第 0011–0013 批的 34 个模块中，这次编译通过 2 个，其余 32 个待验证。先前本地 Windows 下载锁定工具链超时，以上结果取自 Actions。未运行 Comparator。
- [锁定版编译记录](validation/0014.json)及 [Actions 日志](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49271658269/job/151591194842)对应提交 944aeba。第 0011–0014 批共 49 份，其中 11 份在 Lean 4.34.1 和匹配的 mathlib 下编译通过，另 38 份未验证。第 0014 批通过 4 份，11 份未验证。RootAlias 另外通过。Comparator 未运行。批次文件保留入库时的状态。

- [第 0015 批编译记录](validation/0015.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49283250598/job/151631219670)。锁定 Lean 4.34.1 和 mathlib 后，14 个目标全部通过，包括本批 BasisInteriorWitness、CommonChartPointEquality。其余 18 份未验证。第 0011–0015 批共 69 份，13 份通过，56 份未验证。未运行 Comparator。
- [第 0016 批编译记录](validation/0016.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49302471689/job/151698099122)。固定版本的 15 项编译均通过，其中本批 FactorThroughConstants 通过，另外 19 份未验证。第 0011–0016 批合计 89 份，14 份通过，75 份未验证。未运行 Comparator。
- [第 0019 批编译记录](validation/0019.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49328904382/job/151792321898)。锁定环境下 17 个目标全部通过，包括第 0019 批的 OverPullbackProperties 与 ProductProjections。本批其余 18 份未验证。第 0011–0019 批共 149 份，16 份编译通过，133 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0020 批编译记录](validation/0020.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49335844090/job/151817313195)。锁定环境下 18 个目标全部通过，包括第 0020 批的 RestrictionRingPushout。本批其余 19 份未验证。第 0011–0020 批共 169 份，17 份编译通过，152 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0021 批编译记录](validation/0021.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49340775465/job/151835125371)。锁定环境下 19 个目标全部通过，包括第 0021 批的 SmoothFiberAlgebra。本批其余 19 份未验证。第 0011–0021 批共 189 份，18 份编译通过，171 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0022 批编译记录](validation/0022.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49354168346/job/151883360265)。锁定环境下 20 个目标全部通过，包括第 0022 批的 TestGluing。本批其余 19 份未验证。第 0011–0022 批共 209 份，19 份编译通过，190 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0023 批编译记录](validation/0023.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49359607561/job/151902740400)。锁定环境下 21 个目标全部通过，包括第 0023 批的 ResidueDetection。本批其余 19 份未验证。第 0011–0023 批共 229 份，20 份编译通过，209 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0024 批编译记录](validation/0024.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49366980462/job/151929252855)。锁定环境下 24 个目标全部通过，包括第 0024 批的 AlgebraTensorFunctor、AlgebraicallyClosedConstants、AlternatingConeSums。本批其余 17 份未验证。第 0011–0024 批共 249 份，23 份编译通过，226 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0026 批编译记录](validation/0026.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49373449741/job/151952225707)。锁定环境下 27 个目标全部通过，包括第 0026 批的 AssociatedPrimeScalarInjectivity、AugmentedComplexZeroComparison、AuxiliaryLevelFrameBounds。本批其余 17 份未验证。第 0011–0026 批共 289 份，26 份编译通过，263 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0029 批编译记录](validation/0029.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49387997622/job/152004185913)。锁定环境下 30 个目标全部通过，包括第 0029 批的 BasisSplitCoordinate、BasisWithMarkedLabel 和前批的 TestGluingRecognition。本批其余 18 份未验证。第 0011–0029 批共 349 份，29 份编译通过，320 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0030 批编译记录](validation/0030.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/49393571264/job/152024017505)。锁定环境下 31 个目标全部通过，包括第 0030 批的 Bounded/CountSelection。本批其余 19 份未验证。第 0011–0030 批共 369 份，30 份编译通过，339 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0036 批编译记录](validation/0036.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50284613341/job/155099246574)。固定工具链下 36 个目标均通过，包括本批 Cartesian 目录的 DiagramComparison、FamilyFactorization、OpenImmersionCriterion、OpenRestriction 和 PropertyComparison。本批其余 15 份未验证。第 0011–0036 批共 471 份，35 份编译通过，436 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0037 批编译记录](validation/0037.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50456736515/job/155686884665)。固定工具链下 37 个目标均通过，包括本批 Cartesian 目录的 Sections。本批其余 19 份未验证。第 0011–0037 批共 491 份，36 份编译通过，455 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0040 批编译记录](validation/0040.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50468775493/job/155724783798)。固定工具链下 38 个目标均通过，包括本批的 ChangeOfLeftAdjoint。本批其余 19 份未验证。第 0011–0040 批共 551 份，37 份编译通过，514 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0042 批编译记录](validation/0042.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50477669164/job/155752600391)。固定工具链下 39 个目标均通过，包括本批的 ConditionIdeals。本批其余 19 份未验证。第 0011–0042 批共 591 份，38 份编译通过，553 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0043 批编译记录](validation/0043.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50481220358/job/155763493977)。固定工具链下 44 个目标均通过，包括本批的 ConditionRepresentation、EmbeddingCartesianKernels、ImmersionFactorization、EmbeddingKernelIso、IdealParameter。本批其余 15 份未验证。第 0011–0043 批共 611 份，43 份编译通过，568 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0044 批编译记录](validation/0044.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50484294691/job/155772882552)。固定工具链下 45 个目标均通过，包括本批的 SubsetDimensionDrop。本批其余 19 份未验证。第 0011–0044 批共 631 份，44 份编译通过，587 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0045 批编译记录](validation/0045.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50488061126/job/155784391259)。固定工具链下 49 个目标均通过，包括本批的 ClosedRationalPoints、ClosedFppfCovers 与 AcyclicSideComparison，以及补齐依赖后的 CochainProducts。本批其余 17 份未验证。第 0011–0045 批共 651 份，48 份编译通过，603 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0046 批编译记录](validation/0046.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50490481359/job/155791805405)。固定工具链下 57 个目标均通过，包括本批的 Head、HeadCohomology、HeadFunctor、OppositeComparison、ZeroCycles、ZeroKernel、ScalarExtensionKernel、CocycleSquareSymmetry。本批其余 12 份未验证。第 0011–0046 批共 671 份，56 份编译通过，615 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0047 批编译记录](validation/0047.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50492165659/job/155796948602)。固定工具链下 57 个目标均通过。该次复编沿用上批目标。本批未增加目标，20 份均未验证。第 0011–0047 批共 691 份，56 份编译通过，635 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0048 批编译记录](validation/0048.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50494997621/job/155805711874)。固定工具链下 59 个目标均通过。本批新增 TensorMaps、TensorScalarCompatibility 通过，另 18 份未验证。第 0011–0048 批共 711 份，58 份编译通过，653 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0049 批编译记录](validation/0049.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50497845581/job/155814345625)。固定工具链下 59 个目标均通过。该次复编沿用上批目标。本批未增加目标，20 份均未验证。第 0011–0049 批共 731 份，58 份编译通过，673 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0050 批编译记录](validation/0050.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50501420885/job/155825413175)。固定工具链下 59 个目标均通过。该次复编沿用上批目标。本批未增加目标，20 份均未验证。第 0011–0050 批共 751 份，58 份编译通过，693 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0051 批编译记录](validation/0051.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50504505350/job/155834922734)。固定工具链下 61 个目标均通过。本批 ColimitDirectedCover 及第 0036 批 Cartesian/DiagramGluing 首次通过。本批另 19 份未验证。第 0011–0051 批共 771 份，60 份编译通过，711 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0052 批编译记录](validation/0052.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50509998852/job/155851953056)。固定工具链下 65 个目标均通过。本批 Common/PullbackRecoveryIso、CompatibleScalarTensorMap、CompatibleTensorScalarAction 及第 0028 批 Base/ChangedComparisonIso 首次通过。本批另 17 份未验证。第 0011–0052 批共 791 份，64 份编译通过，727 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0053 批编译记录](validation/0053.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50514238794/job/155865077368)。固定工具链下 68 个目标均通过。本批 ComplexGaussian、ComponentwiseClosedDimensionDrop、CompositeParameterPoints 首次通过，另 17 份未验证。第 0011–0053 批共 811 份，67 份编译通过，744 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0054 批编译记录](validation/0054.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50516351173/job/155871630586)。固定工具链下 70 个目标均通过。本批 Connected/ArtinianReduced 和 Connected/IntegralAlgebra 首次通过，另 18 份未验证。第 0011–0054 批共 831 份，69 份编译通过，762 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0055 批编译记录](validation/0055.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50519512216/job/155881485632)。固定工具链下 75 个目标均通过。本批 GroupMaps、GroupIsomorphisms、SheafInverseImage、InverseImageCoherence 及第 0014 批 Additive/SheafInverseImageComposition 首次通过。本批另 16 份未验证。第 0011–0055 批共 851 份，74 份编译通过，777 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0056 批编译记录](validation/0056.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50526867187/job/155904391483)。固定工具链下 84 个目标均通过。本批 Iff、Morphisms、Product、Translations、ConvexSeparation、ConvexPositiveFunctionalInterior 及第 0054 批 Constant/BaseChange 和第 0055 批 ConstantScheme/GlobalFunctions、FunctionCoordinates 首次通过。本批另 14 份未验证。第 0011–0056 批共 871 份，83 份编译通过，788 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0057 批编译记录](validation/0057.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50529647852/job/155913030230)。固定工具链下 85 个目标均通过。本批 CoprimeIntegerModuleDivision 首次通过。其余 19 份未验证。第 0011–0057 批共 891 份，84 份编译通过，807 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0058 批编译记录](validation/0058.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50533793837/job/155925998394)。固定工具链下 87 个目标均通过。本批 DenseCoefficientRanks、DiagramBaseChangeComposition 首次通过。其余 18 份未验证。第 0011–0058 批共 911 份，86 份编译通过，825 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0059 批编译记录](validation/0059.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50538584467/job/155940997206)。固定工具链下 90 个目标均通过。本批 DifferentialCoefficientIdeal、DifferentialIdealPointSupport、OpenRefinement 首次通过。其余 17 份未验证。第 0011–0059 批共 931 份，89 份编译通过，842 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0060 批编译记录](validation/0060.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50542148613/job/155952196591)。固定工具链下 92 个目标均通过。本批 DominantOpen 和第 0058 批 DenseOpen 首次通过。本批其余 19 份未验证。第 0011–0060 批共 951 份，91 份编译通过，860 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0061 批编译记录](validation/0061.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50545335590/job/155962127275)。固定工具链下 94 个目标均通过。本批 Dual/CoordinateTransform 和 EffectiveEpiFunctionDescent 首次通过。其余 18 份未验证。第 0011–0061 批共 971 份，93 份编译通过，878 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0062 批编译记录](validation/0062.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50548781132/job/155972885764)。固定工具链下 94 个目标均通过。本批未新增编译目标，20 份均未验证。第 0011–0062 批共 991 份，93 份编译通过，898 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0063 批编译记录](validation/0063.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50552019266/job/155983029024)。固定工具链下 99 个目标均通过。本批四个目标和第 0052 批 CommutingDifferenceAnnihilation 编译通过，本批其余 16 份未验证。第 0011–0063 批共 1011 份，98 份编译通过，913 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0064 批编译记录](validation/0064.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50558168049/job/156002292218)。固定工具链下 109 个目标均通过。本批七个目标，以及第 0054 批 Connected/FiberEquality 和第 0059 批 DifferentialCoordinatesEtale、DimensionEtaleRingMaps 编译通过。本批其余 13 份未验证。第 0011–0064 批共 1031 份，108 份编译通过，923 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0065 批编译记录](validation/0065.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50560497789/job/156009725741)。固定工具链下 112 个目标均通过。本批三个 Ext 目标编译通过，其余 17 份未验证。第 0011–0065 批共 1051 份，111 份编译通过，940 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0066 批编译记录](validation/0066.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50563767224/job/156020001093)。固定工具链下 117 个目标均通过。本批三个目标和第 0036 批 Cartesian/BaseChangeMap、Cartesian/BaseChangeNaturality 编译通过。本批其余 17 份未验证。第 0011–0066 批共 1071 份，116 份编译通过，955 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0069 批编译记录](validation/0069.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50568923757/job/156036045127)。固定工具链下 121 个目标均通过。第 0067 批 SectionRestriction、第 0068 批 MultiplicationBounds 和 SmoothStalkCriterion、新版第 0021 批 SmoothFiberAlgebra 和 SmoothFiberCriterion 编译通过。第 0067–0069 批在这次常规构建中分别尚有 19、5、6 份未验证。修订的 Lake 配置也未验证。按常规 CI 口径，第 0011–0069 批共 1104 份，120 份编译通过，984 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0070 批编译记录](validation/0070.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50571995290/job/156045841692)。固定工具链下 123 个目标均通过。本批 FiberFlatCriterion、FiberScalar 编译通过。其余 18 份未由该构建验证。按常规 CI 口径，第 0011–0070 批共 1124 份，122 份编译通过，1002 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0071 批编译记录](validation/0071.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50575252991/job/156056074585)。固定工具链下 123 个目标均通过。第 0071 批未新增编译目标，其中 20 份均未由本次作业验证。按常规 CI 口径，第 0011–0071 批共 1144 份，122 份编译通过，1022 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0072 批编译记录](validation/0072.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50577288142/job/156062407142)。固定工具链下 124 个目标均通过。第 0072 批的 PointAffine 编译通过，其余 19 份未由本次作业验证。按常规 CI 口径，第 0011–0072 批共 1164 份，123 份编译通过，1041 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0073 批编译记录](validation/0073.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50579579390/job/156069510575)。固定工具链下 137 个目标均通过。第 0073 批的 7 个新目标及早前批次 6 个依赖已齐的目标均通过。本批另 13 份尚未验证编译。按常规 CI 口径，第 0011–0073 批共 1184 份，136 份编译通过，1048 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0074 批编译记录](validation/0074.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50581464940/job/156075354719)。固定工具链下 147 个目标均通过。第 0074 批的 7 个新目标及早前批次 3 个依赖已齐的目标均通过。本批另 13 份尚未验证编译。按常规 CI 口径，第 0011–0074 批共 1204 份，146 份编译通过，1058 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0075 批编译记录](validation/0075.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50583433911/job/156081422739)。固定工具链下 148 个目标均通过。第 0075 批的 GeneratorHeightBound 通过，另 19 份尚未验证编译。按常规 CI 口径，第 0011–0075 批共 1224 份，147 份编译通过，1077 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0076 批编译记录](validation/0076.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50585735713/job/156088455996)。固定工具链下 157 个目标均通过。第 0076 批的 8 个新目标和早前批次的 AnnihilatorLocalization 通过。本批另 12 份尚未验证编译。按常规 CI 口径，第 0011–0076 批共 1244 份，156 份编译通过，1088 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0077 批编译记录](validation/0077.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50587701891/job/156094530735)。固定工具链下 164 个目标均通过。第 0077 批新增 6 个目标以及先前的 DependentTensorCoefficients 通过。该批另外 14 份尚未验证编译。按常规 CI 口径，第 0011–0077 批共 1264 份，163 份编译通过，1101 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0078 批编译记录](validation/0078.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50589651870/job/156100562573)。固定工具链下 164 个目标均通过。第 0078 批未新增编译目标，20 份副本均未验证编译，先前 164 个目标通过。按常规 CI 口径，第 0011–0078 批共 1284 份，163 份编译通过，1121 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0079 批编译记录](validation/0079.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50592817937/job/156110264151)。固定工具链下 166 个目标均通过。第 0079 批的 FirstQuadrantTotalSigns 和 FirstQuadrantTotalCoordinates 首次通过，另 18 份未验证编译。按常规 CI 口径，第 0011–0079 批共 1304 份，165 份编译通过，1139 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0080 批编译记录](validation/0080.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50594942094/job/156116785854)。固定工具链下 167 个目标均通过。第 0080 批的 Flat/AlgebraMapDescent 首次通过，另 19 份未验证编译。按常规 CI 口径，第 0011–0080 批共 1324 份，166 份编译通过，1158 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0081 批编译记录](validation/0081.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50596856382/job/156122743645)。固定工具链下 181 个目标均通过。第 0081 批的 9 份与早前的 5 份新增目标首次通过，另 11 份未验证编译。按常规 CI 口径，第 0011–0081 批共 1344 份，180 份编译通过，1164 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0082 批编译记录](validation/0082.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50598583944/job/156128152185)。固定工具链下 182 个目标均通过。第 0082 批新增的 FourNaturalitySquares 通过，另 19 份未验证编译。按常规 CI 口径，第 0011–0082 批共 1364 份，181 份编译通过，1183 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0083 批编译记录](validation/0083.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50600458730/job/156133969935)。固定工具链下 182 个目标均通过。第 0083 批尚缺译库内依赖，20 份均未验证编译。按常规 CI 口径，第 0011–0083 批共 1384 份，181 份编译通过，1203 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0084 批编译记录](validation/0084.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50605588444/job/156150051284)。固定工具链下 187 个目标均通过。第 0084 批的 5 份新增目标首次通过，另 15 份未验证编译。按常规 CI 口径，第 0011–0084 批共 1404 份，186 份编译通过，1218 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0085 批编译记录](validation/0085.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50609498627/job/156162391247)。固定工具链下 187 个目标均通过。本批未增加编译目标，20 份均未验证编译。按常规 CI 口径，第 0011–0085 批共 1424 份，186 份编译通过，1238 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0086 批编译记录](validation/0086.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50611481328/job/156168604321)。固定工具链下 187 个目标均通过。本批 20 份尚未纳入编译，均标为未验证。按常规 CI 口径，第 0011–0086 批共 1444 份，186 份编译通过，1258 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0087 批编译记录](validation/0087.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50613030753/job/156173458709)。固定工具链下 189 个目标均通过。本批 ConnectednessFieldTests 已编译，其余 19 份未验证。另补验较早批次的 Connected/OpenGluing。按常规 CI 口径，第 0011–0087 批共 1464 份，188 份编译通过，1276 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0088 批编译记录](validation/0088.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50614965961/job/156179571250)。固定工具链下 190 个目标均通过。本批 FunctionsConnectedness 已编译，其余 19 份未验证。按常规 CI 口径，第 0011–0088 批共 1484 份，189 份编译通过，1295 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0089 批编译记录](validation/0089.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50617433770/job/156187282213)。固定工具链下 192 个目标均通过。本批 PullbackFromCharts 已编译，其余 19 份未验证。另补验较早批次的 Cartesian/DiagramGlobalRecovery。按常规 CI 口径，第 0011–0089 批共 1504 份，191 份编译通过，1313 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0090 批编译记录](validation/0090.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50619140338/job/156192581859)。固定工具链下 193 个目标均通过。本批 EmbeddingNumerics 已编译，其余 19 份未验证。按常规 CI 口径，第 0011–0090 批共 1524 份，192 份编译通过，1332 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0091 批编译记录](validation/0091.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50621422065/job/156199726665)。固定工具链下 193 个目标均通过。本批 20 份均未验证编译。按常规 CI 口径，第 0011–0091 批共 1544 份，192 份编译通过，1352 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0092 批编译记录](validation/0092.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50623535785/job/156206310982)。固定工具链下 193 个目标均通过。本批 20 份均未验证编译。按常规 CI 口径，第 0011–0092 批共 1564 份，192 份编译通过，1372 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0093 批编译记录](validation/0093.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50627964175/job/156220070270)。固定工具链下 193 个目标均通过。本批 20 份均未验证编译。按常规 CI 口径，第 0011–0093 批共 1584 份，192 份编译通过，1392 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0094 批编译记录](validation/0094.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50630510723/job/156227994100)。固定工具链下 196 个目标均通过。本批 3 份编译通过，其余 17 份未验证编译。按常规 CI 口径，第 0011–0094 批共 1604 份，195 份编译通过，1409 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0095 批编译记录](validation/0095.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50632833347/job/156235349459)。固定工具链下 196 个目标均通过。本批 20 份均未验证编译。按常规 CI 口径，第 0011–0095 批共 1624 份，195 份编译通过，1429 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0096 批编译记录](validation/0096.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50637239849/job/156249149871)。固定工具链下 201 个目标均通过。本批 AwayEvaluation、ClosedPointIrreducibility、ChartEvaluationComposition、ChartEvaluationEquality、ChartOverlapEvaluation 首次编译通过。本批其余 15 份未验证编译。按常规 CI 口径，第 0011–0096 批共 1644 份，200 份编译通过，1444 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0097 批编译记录](validation/0097.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50640060830/job/156258004937)。固定工具链下 209 个目标均通过。本批 Coordinates、MultiplicationMatrices、ComponentMultiplication、IdealIncidence 首次编译通过。另补验早前的 HomogeneousQuotients、DegreewiseRelations、GradedIdealReconstruction、GradedRelations。本批其余 16 份未验证编译。按常规 CI 口径，第 0011–0097 批共 1664 份，208 份编译通过，1456 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0098 批编译记录](validation/0098.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50642720212/job/156266306167)。固定工具链下 214 个目标均通过。本批 SubalgebraChartEmbedding、HomologyInjective、HomologySpecifiedCycles 首次编译通过。另补验早前的 ChartCrossMultiplication、ChartEndomorphismIdentity。本批其余 17 份未验证编译。按常规 CI 口径，第 0011–0098 批共 1684 份，213 份编译通过，1471 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0099 批编译记录](validation/0099.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50646970535/job/156279666070)。固定工具链下 214 个目标均通过。本批 20 份均未验证编译。按常规 CI 口径，第 0011–0099 批共 1704 份，213 份编译通过，1491 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0100 批编译记录](validation/0100.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50649234793/job/156286770267)。固定工具链下 218 个目标均通过。本批 IntegralClosedSupport、IntegralFinite、IntegralScheme、InteriorPositiveCoefficientRelation 首次编译通过。本批其余 16 份未验证编译。按常规 CI 口径，第 0011–0100 批共 1724 份，217 份编译通过，1507 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0101 批编译记录](validation/0101.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50658155265/job/156314715286)。固定工具链下 218 个目标均通过。本批 20 份均未验证编译。按常规 CI 口径，第 0011–0101 批共 1744 份，217 份编译通过，1527 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0102 批编译记录](validation/0102.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50663063547/job/156329940447)。固定工具链下 218 个目标均通过。本批 20 份均未验证编译。按常规 CI 口径，第 0011–0102 批共 1764 份，217 份编译通过，1547 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0103 批编译记录](validation/0103.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50665356809/job/156337181873)。固定工具链下 223 个目标均通过。本批 Cochains、InverseModelFactorization、Cofaces、Differential 首次编译通过。另补验早前的 Isomorphism。本批其余 16 份未验证编译。按常规 CI 口径，第 0011–0103 批共 1784 份，222 份编译通过，1562 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0104 批编译记录](validation/0104.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50667221495/job/156342949706)。固定工具链下 227 个目标均通过。本批 IsoTransportConjugation、Isogenies、FamilyTransport、TargetTransport 首次编译通过。本批其余 16 份未验证编译。按常规 CI 口径，第 0011–0104 批共 1804 份，226 份编译通过，1578 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0105 批编译记录](validation/0105.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50669137941/job/156348920314)。固定工具链下 230 个目标均通过。本批 PullbackMapEquality、PullbackRecoveryIso、KernelDimensionCriterion 首次编译通过。本批其余 17 份未验证编译。按常规 CI 口径，第 0011–0105 批共 1824 份，229 份编译通过，1595 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0106 批编译记录](validation/0106.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50671246739/job/156355563399)。固定工具链下 235 个目标均通过。本批 KernelTransportEquiv、BaseChange、Data 首次编译通过。另补验早前的 CompletionTensor、BaseChange。本批其余 17 份未验证编译。按常规 CI 口径，第 0011–0106 批共 1844 份，234 份编译通过，1610 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0107 批编译记录](validation/0107.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50672963040/job/156361008438)。固定工具链下 236 个目标均通过。本批 LabelEnumeration 首次编译通过。本批其余 19 份未验证编译。按常规 CI 口径，第 0011–0107 批共 1864 份，235 份编译通过，1629 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0108 批编译记录](validation/0108.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50675318271/job/156368410541)。固定工具链下 237 个目标均通过。本批 PrimeDepth 首次编译通过。本批其余 19 份未验证编译。按常规 CI 口径，第 0011–0108 批共 1884 份，236 份编译通过，1648 份未验证。另有 RootAlias 通过。未运行 Comparator。
- [第 0109 批编译记录](validation/0109.json)对应[分支推送作业](https://github.com/liyiliuxingyu/openai-math-chinese-translation/actions/runs/50677189336/job/156374401583)。固定工具链下 237 个目标均通过。本批 20 份均未验证编译。按常规 CI 口径，第 0011–0109 批共 1904 份，236 份编译通过，1668 份未验证。另有 RootAlias 通过。未运行 Comparator。

## 核对与接续

在本目录中用 Python 3.10 或更高版本运行。前三条命令无需联网。压缩清单解压后每行是一个相对 `lean/` 的 UTF-8 路径。CSV 的待处理项留空注释数，避免将未检查文件误作没有注释的文件。

```sh
python3 -m unittest
python3 verify.py
python3 inventory.py --next 20
python3 inventory.py --csv /tmp/lean-progress.csv
```

有包含底本提交的上游 Git 仓库时，可以复查所有路径及已收入文件。下列命令中的路径须换成本地仓库路径。支持裸仓库，部分克隆在读取缺失对象时可能联网。

```sh
python3 inventory.py --upstream /path/to/math --next 0
python3 verify.py --upstream /path/to/math
```

程序逐文件核对上游 Git 对象、本地 SHA-256、去除译本标记后的非注释文本、注释边界及换行数，并检查反引号片段、美元符号内的公式及链接。遇到特殊语法须另行对照底本复核。校验不能判定数学译意是否正确。

## 在完整源码中使用

```sh
python3 prepare.py /path/to/new-math-zh
```

这个可选步骤会在一个新目录检出锁定版本的完整 Lean 源码，下载量较大。也可用 `--upstream` 指向已有上游仓库的绝对路径。脚本先核对译本，再覆盖新目录中已有译文的文件。未收入的模块沿用上游原文。工具链见 [lean-toolchain](lean/lean-toolchain)，依赖版本见 [lake-manifest.json](lean/lake-manifest.json)。脚本不安装依赖或执行编译。参见 [上游构建说明](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/README.md)。

## 续译一批注释

`batch.py` 根据全库清单选取指定前缀下尚未收录的文件，从固定提交提取原注释，逐条记录源文件和行号。可先用 `inventory.py --next 10` 确定起点。以下命令中的路径为示例。

```sh
python3 batch.py extract --upstream /path/to/math --prefix OAI/ --limit 10 --output /tmp/comments.json
```

在生成的 JSON 中填写每条注释的 `zh`。保留换行、空行、Markdown 结构、标识符、数式、链接与原有署名。遇到公式、数字或文字与声明不符时，先核对相应 Lean 代码，并记录歧义。不要改动原文或添加占位译文。

- [许可头与署名的中文对照](license-notes.json)在 Lean 源码之外单列。第 0110 批结束时共核对 353 处，按合并空白后的英文全文去重为 15 种。每种附一个实例路径，许可头译文不重复计入注释数。新遇到的许可头须在此表补译，验证脚本检查匹配、年份、链接和实例路径。
- `keep` 非空时原样保留。许可头与正文混排、嵌套注释等特殊情形需单独复核。
- 只含记号或代码的注释可以把 `zh` 留空，并在 `reason` 中填“纯公式”“纯符号”或“纯代码”。有可译正文时必须填写译文。
- 原文件没有注释时，保留空的注释数组。写入时逐字节复制该文件。

```sh
python3 batch.py apply --upstream /path/to/math --input /tmp/comments.json
python3 verify.py --upstream /path/to/math
python3 inventory.py --upstream /path/to/math --next 10
python3 inventory.py --report > PROGRESS.md
python3 -m unittest
```

脚本会重新提取同批原件，逐项比对源文件、注释、译文和批次范围，写入新副本及清单。已有副本不会被覆盖。若他人已提交同批文件，先同步最新版本后重新提取。发布前需核对变更范围、更新上方进度表并复核译意。脚本本身不向远程仓库提交。

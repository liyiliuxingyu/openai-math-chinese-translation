# 第 173 篇有限计算复核

[原说明](../../original/0173/verification/README.md)列出程序与文中结论的对应关系。直接运行原入口因缺少 SOURCE-MANIFEST.json 中断。归档中也没有 saved-original 对照输出。

[辅助脚本](verify_certificate.py)先按[对象清单](source_provenance.json)检查 reproduce.py 及十个程序，再在临时目录中用这十份文件的 SHA-256 构造所需清单。清单只说明本次运行使用了这些原件。未修改原入口、程序、断言或结果判定。保留原有依赖次序，由第一步生成后续所需的采样数据。

在仓库根目录的新虚拟环境内运行，最后一个参数须为不存在的路径。

~~~sh
python -m pip install -r paper_updates/original/0173/verification/requirements.txt
python -I -B paper_updates/qa/0173/verify_certificate.py run-173
~~~

使用 CPython 3.12.13 和 SymPy 1.14.0，优化级别为零。两次分别在新目录中运行。两次入口退出码均为 0，RUN.json 中总结果与十个分项均为真，每项退出码均为 0。两次输出清单中的哈希逐项相同。[复算记录](certificate.json)保留输入、输出及临时清单的摘要和两轮逐项结果，略去本地绝对路径。没有上游留存输出可比，原入口的 matches_saved_original_bytes 为假，不据此判定成败。

覆盖范围为标量节点与区间和、尾界与插值、微分恒等式、解析带常数、弦因子以及线段问题的辅助和、中等宽度多项式与三次界、较大宽度区间与尾界。未独立证明由几何及分析问题到这些有限计算的化归。

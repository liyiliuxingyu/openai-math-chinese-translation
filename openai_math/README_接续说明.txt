OpenAI math 全文中文翻译工程接续说明（2026-12-04）

固定上游为 https://github.com/openai/math，提交 4eaee87548250b2682affda7d05d947c05554bae。目录收录 721 篇现行稿件，分属 373 个成果族。

已完成第 001–093 篇，剩余 628 篇。第 093 篇 21 页，最新合订本 4835 页。
第 093 篇终审记录见 math_translation/qa/0093/release_review.json。
第 093 篇完整译本见 output/093_任意极化曲面上的极大Seshadri常数_中文全译.pdf。

从本文件所在目录运行
    python verify_project.py --json
    python resume.py status --json
    python resume.py next --json

最新合订本见 output/OpenAI_math_中文全译_第001至093篇_合订本.pdf。
目录和逐篇状态见 math_translation/source_catalog/catalog.json、math_translation/progress.json 及 handoff_state.json。

使用 python portable_tex.py prepare 准备 TeX 格式，再运行 python resume.py doctor --json 检查依赖。对登记完成的篇目运行 python resume.py build 四位篇号，结果写在 runtime/build。安装 PyMuPDF 后，python tools/rebuild_combined.py 可从上一卷和新单篇重建目前的合订本，并在 runtime/combined 保存通过逐页及链接校验的结果。重打包前先核对实际改动，再用 python verify_project.py --create-manifest 冻结新清单并重新验证。

后续仍须逐句翻译全部证明、书目和公式中的文字，保持公式、引用及原文限定条件。独立审校、数学结构核对、编译及最终逐页目视分别留存与文件绑定的证据。前18篇的审查覆盖范围因篇而异，详情见各篇 QA、handoff_state.json 及 historical/20261119/README_接续说明.txt。检验译文的范围限于转录、翻译及排版。

2026-11-19恢复基线、逐篇清单、历史审校范围和构建证据的完整说明见 historical/20261119/README_接续说明.txt；其中计数和下一篇均截至当日。

第 094 篇 Maximal Multipoint Seshadri Constants in Higher Dimensions 的 22 个英文原文件已与固定目录逐个核对，见 math_translation/original/0094。
第 094 篇已译进度：第094篇改变两个截距的证明、两幅配图及图注已译。其他章节正在同一恢复分支汇集。
接续位置为 先回读恢复分支 recovery/094-translation-49f5e54（已核实的提交 b0dac9da0d547c7148cb9f87d3ec23c7bb567665），以固定原稿build/main.tex为入口逐一核对六节正文及参考文献，核对两幅图、公式、引文，并从清洁目录独立编译。

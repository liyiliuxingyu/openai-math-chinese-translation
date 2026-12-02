OpenAI math 全文中文翻译工程接续说明（2026-12-02）

固定上游为 https://github.com/openai/math，提交 4eaee87548250b2682affda7d05d947c05554bae。目录收录 721 篇现行稿件，分属 373 个成果族。

已完成第 001–060 篇，剩余 661 篇。第 060 篇 73 页，最新合订本 3161 页。
第 060 篇终审记录见 math_translation/qa/0060/release_review.json。
第 060 篇完整译本见 output/060_K3 曲面二次轨迹上的代数 Kuga--Satake 对应与霍奇猜想_中文全译.pdf。

从本文件所在目录运行
    python verify_project.py --json
    python resume.py status --json
    python resume.py next --json

最新合订本见 output/OpenAI_math_中文全译_第001至060篇_合订本.pdf。
目录和逐篇状态见 math_translation/source_catalog/catalog.json、math_translation/progress.json 及 handoff_state.json。

使用 python portable_tex.py prepare 准备 TeX 格式，再运行 python resume.py doctor --json 检查依赖。对登记完成的篇目运行 python resume.py build 四位篇号，结果写在 runtime/build。安装 PyMuPDF 后，python tools/rebuild_combined.py 可从上一卷和新单篇重建目前的合订本，并在 runtime/combined 保存通过逐页及链接校验的结果。重打包前先核对实际改动，再用 python verify_project.py --create-manifest 冻结新清单并重新验证。

后续仍须逐句翻译全部证明、书目和公式中的文字，保持公式、引用及原文限定条件。独立审校、数学结构核对、编译及最终逐页目视分别留存与文件绑定的证据。前18篇的审查覆盖范围因篇而异，详情见各篇 QA、handoff_state.json 及 historical/20261119/README_接续说明.txt。检验译文的范围限于转录、翻译及排版。

2026-11-19恢复基线、逐篇清单、历史审校范围和构建证据的完整说明见 historical/20261119/README_接续说明.txt；其中计数和下一篇均截至当日。

第 061 篇的 3 个英文原文件已与固定目录逐个比对，见 math_translation/original/0061。
第 061 篇已译摘要、第 1 至 4 节全文（含两个主定理、张量判据、所有周期的二次域作用及 Weil 平面定理的几何起始构造），并保留全部 41 条双语书目及引文定位说明。接续位置：build/paper.tex 第 3027 行，第 5 节开头。

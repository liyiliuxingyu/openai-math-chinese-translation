OpenAI math 全文中文翻译工程接续说明（2026-12-01）

固定上游为 https://github.com/openai/math，提交 4eaee87548250b2682affda7d05d947c05554bae。目录收录 721 篇现行稿件，分属 373 个成果族。

已完成第 001–020 篇，剩余 701 篇。第 020 篇 67 页，最新合订本 1196 页。
第 020 篇终审记录见 math_translation/qa/0020/release_review.json。下一篇为第 021 篇。
第 020 篇完整译本见 output/020_素数2处的Fontaine–Mazur模性_中文全译.pdf。

从本文件所在目录运行
    python verify_project.py --json
    python resume.py status --json
    python resume.py next --json

最新合订本见 output/OpenAI_math_中文全译_第001至020篇_合订本.pdf。
第020篇英文入口为 math_translation/original/0020/build/main.tex；原稿与上游的逐文件校验见 math_translation/qa/0020/source_provenance.json。
目录和逐篇状态见 math_translation/source_catalog/catalog.json、math_translation/progress.json 及 handoff_state.json。

使用 python portable_tex.py prepare 准备 TeX 格式，再运行 python resume.py doctor --json 检查依赖。对登记完成的篇目运行 python resume.py build 四位篇号，结果写在 runtime/build。安装 PyMuPDF 后，python tools/rebuild_combined.py 可从上一卷和新单篇重建目前的合订本，并在 runtime/combined 保存通过逐页及链接校验的结果。重打包前先核对实际改动，再用 python verify_project.py --create-manifest 冻结新清单并重新验证。

后续仍须逐句翻译全部证明、书目和公式中的文字，保持公式、引用及原文限定条件。独立审校、数学结构核对、编译及最终逐页目视分别留存与文件绑定的证据。前18篇的审查覆盖范围因篇而异，详情见各篇 QA、handoff_state.json 及 historical/20261119/README_接续说明.txt。检验译文的范围限于转录、翻译及排版。

2026-11-19恢复基线、逐篇清单、历史审校范围和构建证据的完整说明见 historical/20261119/README_接续说明.txt；其中计数和下一篇均截至当日。

第 021 篇的 13 个英文原文件已与固定目录逐个比对，见 math_translation/original/0021。
第 021 篇中文节选 19 页，已译摘要、第 1–2 节及第 3 节至第 3.4 节末，含图 1–2、常用记号表及所引文献。下一处为 build/sections/02-transference.tex，第 3.5 节 Absolute bounds, including the adjoint measures。

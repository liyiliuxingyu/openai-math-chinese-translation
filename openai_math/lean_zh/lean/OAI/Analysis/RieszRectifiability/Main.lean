import OAI.Analysis.RieszRectifiability.BallMaps
import OAI.Analysis.RieszRectifiability.PerMeasure
import Mathlib
import OAI.Analysis.RieszRectifiability.Restart.OriginalADUniformRestartSurfacePieces
import OAI.Analysis.RieszRectifiability.Uniformity.Rectifiability
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-!
# 定量 Riesz 可求长性

由重启过程构造的曲面片段
用于证明一致性定理。该定理中的正质量占比和有限的 Lipschitz 上界
均可先于测度及其支撑球选定。
-/

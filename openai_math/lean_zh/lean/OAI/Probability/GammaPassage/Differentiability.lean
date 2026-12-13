import OAI.Probability.GammaPassage.ActualNoCorner
import OAI.Probability.GammaPassage.AnalyticSpecialization
import OAI.Probability.GammaPassage.ActualTimeConstant
import OAI.Probability.GammaPassage.Target
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# Gamma 权重下的可微性

论文 *平面指数首达渗流极限形状的严格凸性与可微性* 中的
定理 `thm:gamma-differentiability`。
对于每个固定的实方向，均断言相应的通过时间极限几乎必然存在。
-/

namespace GammaFPP
open PlanarFPP MeasureTheory

/-- 平面 Gamma 首达渗流的可微性与正则 C¹ 边界坐标图。 -/
theorem gamma_differentiability : GammaDifferentiabilityTarget := by
  intro shape rate hs hr Ω _ P τ h
  have hnc : Analytic.NoCornerWedge (gammaMeanNorm h hs hr) := by
    intro b hb
    simpa [PlanarFPP.extremeSlope] using
      CrossingBridge.gamma_no_corner h hs hr b hb
  exact Analytic.gammaMeanNorm_target_conjunction_of_inputs h hs hr
    (h.isTimeConstant hs hr) hnc

end GammaFPP

end OAI

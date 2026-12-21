import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MonomorphicOpenTo
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 单态开图的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在原基底上的概形范畴中表述
单态开图粘合的笛卡儿坐标图方块。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

variable {S : Scheme.{u}} {M : Over S} {J : Type u}
    (C : MonomorphicOpenTo.MonomorphicOpenCharts M J)

theorem MonomorphicOpenTo.MonomorphicOpenCharts.chartOver_isPullback (j : J) :
    IsPullback (C.chartOver j) (C.chartMap j) C.inclusion (C.baseMap j) := by
  apply IsPullback.of_map_of_faithful (Over.forget S)
  exact C.chart_isPullback j

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Stable.PolynomialRankScheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 粘合后的秩坐标图的交 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GluedRankChartIntersections

noncomputable section

/-! 秩坐标图粘合以后，原来用分母乘积给出的秩坐标图的交
仍是实际的交。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
variable (R : Type u) [CommRing R] {n m : ℕ} (i : Fin m)
variable (j k : Stable.BalancedFrameIndex.StableBalancedFrameIndex.{u} (n + 1) m) (D q : ℕ)

instance stablePolynomialRankChartOver_open : IsOpenImmersion (Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q j).left :=
  Stable.PolynomialRankScheme.stablePolynomialRankChart_open R i D q j

theorem stableRankIntersectionLeftMap_toGlued :
    Stable.RankIntersectionMaps.stableRankIntersectionLeftMap R i j k D q ≫ Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q j =
      Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q (j.intersection k) := by
  apply (cancel_mono (Stable.PolynomialRankScheme.stablePolynomialRankParameterOver R i D q)).mp
  rw [Category.assoc, Stable.PolynomialRankScheme.stablePolynomialRankChartOver_parameter, Stable.PolynomialRankScheme.stablePolynomialRankChartOver_parameter]
  exact Stable.RankChartsOverBase.stableRankIntersectionLeftMap_toStable R i j k D q

theorem stableRankIntersectionRightMap_toGlued :
    Stable.RankIntersectionMaps.stableRankIntersectionRightMap R i j k D q ≫ Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q k =
      Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q (j.intersection k) := by
  apply (cancel_mono (Stable.PolynomialRankScheme.stablePolynomialRankParameterOver R i D q)).mp
  rw [Category.assoc, Stable.PolynomialRankScheme.stablePolynomialRankChartOver_parameter, Stable.PolynomialRankScheme.stablePolynomialRankChartOver_parameter]
  exact Stable.RankChartsOverBase.stableRankIntersectionRightMap_toStable R i j k D q

theorem stableRankGluedChartIntersection_isPullback :
    IsPullback (Stable.RankIntersectionMaps.stableRankIntersectionLeftMap R i j k D q) (Stable.RankIntersectionMaps.stableRankIntersectionRightMap R i j k D q)
      (Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q j) (Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q k) := by
  let hp := Stable.RankChartPullbacks.stableRankChartIntersection_isPullback R i j k D q
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfFactors _ _ (Stable.PolynomialRankScheme.stablePolynomialRankParameterOver R i D q)
    (Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q j) (Stable.PolynomialRankScheme.stablePolynomialRankChartOver R i D q k)
    (Stable.PolynomialRankScheme.stablePolynomialRankChartOver_parameter R i D q j) (Stable.PolynomialRankScheme.stablePolynomialRankChartOver_parameter R i D q k)
    hp.cone hp.isLimit)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GluedRankChartIntersections

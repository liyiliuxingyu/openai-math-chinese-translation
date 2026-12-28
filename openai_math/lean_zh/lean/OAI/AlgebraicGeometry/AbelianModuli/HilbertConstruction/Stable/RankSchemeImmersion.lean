import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Stable.RankAmbientPullback
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 秩概形的浸入 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Stable.RankSchemeImmersion

noncomputable section

/-! 整体多项式秩轨迹到稳定构型开子概形的映射
是拟紧浸入。这两个性质都在向环境空间的各仿射坐标片
所作的实际拉回上检验。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (R : Type u) [CommRing R] {n m : ℕ} (i : Fin m) (D q : ℕ)

instance stablePolynomialRankParameter_isImmersion :
    IsImmersion (PolynomialRankScheme.stablePolynomialRankParameter R (n := n) i D q) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsImmersion)
    (BalancedAffineCover.stableBalancedAffineOpenCover R (r := n + 1) i)).mpr
  intro j
  change BalancedFrameIndex.StableBalancedFrameIndex.{u} (n + 1) m at j
  let hp := RankAmbientPullback.stablePolynomialRankChart_isPullback R i D q j
  have he := hp.isoPullback_inv_snd
  have hi : IsImmersion (hp.isoPullback.inv ≫
      (ConfigurationPolynomialRankLocus.stableConfigurationPolynomialRankInclusion R i j D q).left) := inferInstance
  rw [he] at hi
  exact hi

instance stablePolynomialRankParameter_quasiCompact :
    QuasiCompact (PolynomialRankScheme.stablePolynomialRankParameter R (n := n) i D q) := by
  have : IsZariskiLocalAtTarget @QuasiCompact.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @QuasiCompact)
    (BalancedAffineCover.stableBalancedAffineOpenCover R (r := n + 1) i)).mpr
  intro j
  change BalancedFrameIndex.StableBalancedFrameIndex.{u} (n + 1) m at j
  let hp := RankAmbientPullback.stablePolynomialRankChart_isPullback R i D q j
  have he := hp.isoPullback_inv_snd
  have hi : QuasiCompact (hp.isoPullback.inv ≫
      (ConfigurationPolynomialRankLocus.stableConfigurationPolynomialRankInclusion R i j D q).left) := inferInstance
  rw [he] at hi
  exact hi

instance stablePolynomialRankParameterOver_isImmersion :
    IsImmersion (PolynomialRankScheme.stablePolynomialRankParameterOver R (n := n) i D q).left :=
  stablePolynomialRankParameter_isImmersion R i D q

instance stablePolynomialRankParameterOver_quasiCompact :
    QuasiCompact (PolynomialRankScheme.stablePolynomialRankParameterOver R (n := n) i D q).left :=
  stablePolynomialRankParameter_quasiCompact R i D q

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Stable.RankSchemeImmersion

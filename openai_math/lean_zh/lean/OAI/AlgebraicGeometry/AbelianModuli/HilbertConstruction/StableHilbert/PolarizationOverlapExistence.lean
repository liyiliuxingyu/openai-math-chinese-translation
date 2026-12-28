import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.PolarizationOverlapTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.PolarizationAmbientPoint
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.ExistentialComposition
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 极化交叠提升的存在性 -/

namespace OAI

noncomputable section

namespace AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.PolarizationOverlapExistence.StableHilbertPolarizationOverlap

/-! 所构造的满级转移与极化转移给出极化坐标片在每个原有
稳定 Hilbert 交叠上的实际提升。
这两部分构造都保留了已证明的、与原有拉回映射之间的
各个恒等式。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [IsNoetherianRing R] {n m : ℕ}
    (i : Fin m) (D : ℕ) (H : Polynomial ℚ)
    (hH : HilbertScheme.Presentations.BoundedHilbert.DegreeLocus.GradedHilbert.RankProfileRealizes.{0} n D (HilbertScheme.Presentations.Polynomial.DegreeRankProfile.GradedHilbert.polynomialDegreeRankProfile.{0} n D H) H)
    (hD : HilbertScheme.Presentations.Uniform.FamilyCoordinates.GradedHilbert.uniformHilbertFamilyDegree.{0} n H ≤ D)
    (g : ℕ) (Hm Hi : Polynomial ℚ) (N : ℕ) [NeZero N]
    (labels : Fin m ≃ Multiplicative (Fin (2 * g) → ZMod N))
    (qR : Spec (.of R) ⟶ Spec (.of ℚ))
    (d : ℕ) (hd : 0 < d) (δ : Fin g → ℕ) (hδ : ∀ k, 0 < δ k)
    (j k : Stable.BalancedFrameIndex.StableBalancedFrameIndex.{0} (n + 1) m)

abbrev transport :=
  PolarizationOverlapTransport.StableHilbertPolarizationOverlapTransport.transport (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k

export PolarizationOverlapTransport.StableHilbertPolarizationOverlapTransport
  (transport_toHilbert transport_eq_original)

/-- 由原来的交点和原来的转移给出实际环境开集的交集上的
完整坐标片提升。 -/
def ambientLift : pullback ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k) ⟶
    PolarizationParameter.StableHilbertPolarization.parameter R i k D H hH g Hm Hi N labels qR d hd δ hδ :=
  Pullback.ExistentialComposition.composeExistentialPullbackLifts (C := Over (Spec (.of R)))
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ)
    (IntersectionMaps.stableHilbertIntersectionLeftMap R i j k D H hH hD)
    (IntersectionMaps.stableHilbertIntersectionRightMap R i j k D H hH hD)
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i k D H hH g Hm Hi N labels qR d hd δ hδ)
    (pullback.fst ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (pullback.snd ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (PolarizationAmbientPoint.StableHilbertPolarizationOverlap.exists_ambientBasePoint (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)
    (PolarizationOverlapTransport.StableHilbertPolarizationOverlapTransport.exists_transport_toHilbert (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)

theorem ambientLift_toHilbert :
    (Pullback.ExistentialComposition.composeExistentialPullbackLifts (C := Over (Spec (.of R)))
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ)
    (IntersectionMaps.stableHilbertIntersectionLeftMap R i j k D H hH hD)
    (IntersectionMaps.stableHilbertIntersectionRightMap R i j k D H hH hD)
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i k D H hH g Hm Hi N labels qR d hd δ hδ)
    (pullback.fst ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (pullback.snd ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (PolarizationAmbientPoint.StableHilbertPolarizationOverlap.exists_ambientBasePoint (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)
    (PolarizationOverlapTransport.StableHilbertPolarizationOverlapTransport.exists_transport_toHilbert (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)) ≫
      (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i k D H hH g Hm Hi N labels qR d hd δ hδ) =
        (pullback.snd ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k)) :=
  Pullback.ExistentialComposition.composeExistentialPullbackLifts_over (C := Over (Spec (.of R)))
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ)
    (IntersectionMaps.stableHilbertIntersectionLeftMap R i j k D H hH hD)
    (IntersectionMaps.stableHilbertIntersectionRightMap R i j k D H hH hD)
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i k D H hH g Hm Hi N labels qR d hd δ hδ)
    (pullback.fst ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (pullback.snd ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (PolarizationAmbientPoint.StableHilbertPolarizationOverlap.exists_ambientBasePoint (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)
    (PolarizationOverlapTransport.StableHilbertPolarizationOverlapTransport.exists_transport_toHilbert (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)

end AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.PolarizationOverlapExistence.StableHilbertPolarizationOverlap

namespace AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.PolarizationOverlapExistence

/-! 在对单态射坐标片记录作特化之前，先将原有形式的完整交叠提升
表述为一个存在命题。所选的见证
正是之前构造的复合。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem exists_composedOverlapLift
    {C : Type*} [Category* C] [HasPullbacks C] {X B O Y T Z : C}
    (a : X ⟶ B) (l : O ⟶ B) (r : O ⟶ Z) (k : Y ⟶ Z)
    (p : T ⟶ X) (q : T ⟶ Z)
    (hb : ∃ b : T ⟶ O, b ≫ l = p ≫ a ∧ b ≫ r = q)
    (ht : ∃ t : pullback a l ⟶ Y, t ≫ k = pullback.snd a l ≫ r) :
    ∃ e : T ⟶ Y, e ≫ k = q :=
  ⟨Pullback.ExistentialComposition.composeExistentialPullbackLifts a l r k p q hb ht,
    Pullback.ExistentialComposition.composeExistentialPullbackLifts_over a l r k p q hb ht⟩

private theorem chosen_composedOverlapLift_eq
    {C : Type*} [Category* C] [HasPullbacks C] {X B O Y T Z : C}
    (a : X ⟶ B) (l : O ⟶ B) (r : O ⟶ Z) (k : Y ⟶ Z)
    (p : T ⟶ X) (q : T ⟶ Z)
    (hb : ∃ b : T ⟶ O, b ≫ l = p ≫ a ∧ b ≫ r = q)
    (ht : ∃ t : pullback a l ⟶ Y, t ≫ k = pullback.snd a l ≫ r)
    [Mono k] (he : ∃ e : T ⟶ Y, e ≫ k = q) :
    he.choose = Pullback.ExistentialComposition.composeExistentialPullbackLifts a l r k p q hb ht :=
  (cancel_mono k).mp
    (he.choose_spec.trans (Pullback.ExistentialComposition.composeExistentialPullbackLifts_over a l r k p q hb ht).symm)

namespace StableHilbertPolarizationOverlap
variable (R : Type) [CommRing R] [IsNoetherianRing R] {n m : ℕ}
    (i : Fin m) (D : ℕ) (H : Polynomial ℚ)
    (hH : HilbertScheme.Presentations.BoundedHilbert.DegreeLocus.GradedHilbert.RankProfileRealizes.{0} n D (HilbertScheme.Presentations.Polynomial.DegreeRankProfile.GradedHilbert.polynomialDegreeRankProfile.{0} n D H) H)
    (hD : HilbertScheme.Presentations.Uniform.FamilyCoordinates.GradedHilbert.uniformHilbertFamilyDegree.{0} n H ≤ D)
    (g : ℕ) (Hm Hi : Polynomial ℚ) (N : ℕ) [NeZero N]
    (labels : Fin m ≃ Multiplicative (Fin (2 * g) → ZMod N))
    (qR : Spec (.of R) ⟶ Spec (.of ℚ))
    (d : ℕ) (hd : 0 < d) (δ : Fin g → ℕ) (hδ : ∀ k, 0 < δ k)
    (j k : Stable.BalancedFrameIndex.StableBalancedFrameIndex.{0} (n + 1) m)

theorem exists_ambientLift :
    ∃ e : pullback ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k) ⟶
      PolarizationParameter.StableHilbertPolarization.parameter R i k D H hH g Hm Hi N labels qR d hd δ hδ,
      e ≫ (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i k D H hH g Hm Hi N labels qR d hd δ hδ) = (pullback.snd ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k)) :=
  exists_composedOverlapLift (C := Over (Spec (.of R)))
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ)
    (IntersectionMaps.stableHilbertIntersectionLeftMap R i j k D H hH hD)
    (IntersectionMaps.stableHilbertIntersectionRightMap R i j k D H hH hD)
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i k D H hH g Hm Hi N labels qR d hd δ hδ)
    (pullback.fst ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (pullback.snd ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (PolarizationAmbientPoint.StableHilbertPolarizationOverlap.exists_ambientBasePoint (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)
    (PolarizationOverlapTransport.StableHilbertPolarizationOverlapTransport.exists_transport_toHilbert (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)

/-- 所选的交叠映射等于原有交集提升与原有极化转移
原来的复合。 -/
theorem chosen_ambientLift_eq_original :
    (exists_ambientLift (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k).choose =
      Pullback.ExistentialComposition.composeExistentialPullbackLifts (C := Over (Spec (.of R)))
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ)
    (IntersectionMaps.stableHilbertIntersectionLeftMap R i j k D H hH hD)
    (IntersectionMaps.stableHilbertIntersectionRightMap R i j k D H hH hD)
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i k D H hH g Hm Hi N labels qR d hd δ hδ)
    (pullback.fst ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (pullback.snd ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (PolarizationAmbientPoint.StableHilbertPolarizationOverlap.exists_ambientBasePoint (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)
    (PolarizationOverlapTransport.StableHilbertPolarizationOverlapTransport.exists_transport_toHilbert (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k) :=
  chosen_composedOverlapLift_eq (C := Over (Spec (.of R)))
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ)
    (IntersectionMaps.stableHilbertIntersectionLeftMap R i j k D H hH hD)
    (IntersectionMaps.stableHilbertIntersectionRightMap R i j k D H hH hD)
    (PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i k D H hH g Hm Hi N labels qR d hd δ hδ)
    (pullback.fst ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (pullback.snd ((PolarizationChartMaps.StableHilbertPolarization.toHilbertChart R i j D H hH g Hm Hi N labels qR d hd δ hδ) ≫ (Scheme.stableHilbertChartOver R i D H hH hD j)) (Scheme.stableHilbertChartOver R i D H hH hD k))
    (PolarizationAmbientPoint.StableHilbertPolarizationOverlap.exists_ambientBasePoint (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)
    (PolarizationOverlapTransport.StableHilbertPolarizationOverlapTransport.exists_transport_toHilbert (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)
    (exists_ambientLift (n := n) (m := m) R i D H hH hD g Hm Hi N labels qR d hd δ hδ j k)

end StableHilbertPolarizationOverlap

end AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.PolarizationOverlapExistence

end

end OAI

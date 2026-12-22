import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.FieldPointRankCriterion
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Isogeny.KernelScheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 核的几何平展性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 指定的正极化类型使每个几何核的点数等于其有限平坦次数，因此实际的几何核概形是平展的。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj BigOperators
universe u

theorem Abelian.Schemes.AbelianScheme.Isogeny.HasPolarizationType.kernel_points_card
    {K : Type u} [Field K] [IsAlgClosed K] {g : ℕ}
    {A B : Abelian.Schemes.AbelianScheme g (Spec (.of K))} {p : Abelian.Schemes.AbelianScheme.Isogeny A B} {δ : Fin g → ℕ}
    (hp : p.HasPolarizationType δ) (hδ : ∀ i, 0 < δ i) :
    Nat.card (Over.mk (𝟙 (Spec (.of K))) ⟶ p.kernelScheme) = (∏ i, δ i) ^ 2 := by
  classical
  have hδnz (i : Fin g) : NeZero (δ i) := ⟨Nat.ne_of_gt (hδ i)⟩
  obtain ⟨e⟩ := hp.geometricKernel K (𝟙 _)
  calc
    _ = Nat.card (p.kernelAt (Over.mk (𝟙 (Spec (.of K))))) :=
      Nat.card_congr (p.kernelSchemePointsEquiv _)
    _ = Nat.card (Multiplicative ((∀ i : Fin g, ZMod (δ i)) × (∀ i : Fin g, ZMod (δ i)))) :=
      Nat.card_congr e.toEquiv
    _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_pi, sq]

theorem Abelian.Schemes.AbelianScheme.Isogeny.HasPolarizationType.kernel_etale_overAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] {g : ℕ}
    {A B : Abelian.Schemes.AbelianScheme g (Spec (.of K))} {p : Abelian.Schemes.AbelianScheme.Isogeny A B} {δ : Fin g → ℕ}
    (hp : p.HasPolarizationType δ) (hδ : ∀ i, 0 < δ i) : Etale p.kernelScheme.hom := by
  let x := IsLocalRing.closedPoint K
  apply Finite.FieldPointRankCriterion.finiteFieldScheme_etale_of_point_card_eq p.kernelScheme x
  exact (hp.kernel_points_card hδ).trans
    ((p.kernelScheme_finrank x).trans (hp.degree (η[B.scheme].left x))).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

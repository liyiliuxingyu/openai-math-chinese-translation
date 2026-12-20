import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.AwayEvaluation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 坐标图求值的复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.ChartEvaluationComposition

noncomputable section

/-! 齐次坐标图上的求值与其目标环的同态可交换。
这正是坐标图的环值点所需的自然性。 -/
universe u v w
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Type v} [CommRing A] {B : Type w} [CommRing B]

theorem homogeneousAwayEvaluation_comp (g : ℕ → Submodule R S) [GradedAlgebra g]
    (f : S) (φ : S →+* A) (hf : IsUnit (φ f)) (ψ : A →+* B) :
    ψ.comp (AwayEvaluation.homogeneousAwayEvaluation g f φ hf) =
      AwayEvaluation.homogeneousAwayEvaluation g f (ψ.comp φ) (hf.map ψ) := by
  have h : ψ.comp (IsLocalization.Away.lift f hf : Localization.Away f →+* A) =
      (IsLocalization.Away.lift f (g := ψ.comp φ) (hf.map ψ) : Localization.Away f →+* B) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext x
    simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
  unfold AwayEvaluation.homogeneousAwayEvaluation
  rw [← RingHom.comp_assoc, h]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.ChartEvaluationComposition

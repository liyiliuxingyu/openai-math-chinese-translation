import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 主开集上的求值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.AwayEvaluation

noncomputable section

/-! 若齐次分母的像可逆，则环求值可延拓到
坐标图的零次环，且有精确的交叉相乘公式。 -/
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Type w} [CommRing A]
variable (g : ℕ → Submodule R S) [GradedAlgebra g] (f : S)
variable (φ : S →+* A) (hf : IsUnit (φ f))

def homogeneousAwayEvaluation : HomogeneousLocalization.Away g f →+* A :=
  (IsLocalization.Away.lift f hf : Localization.Away f →+* A).comp
    (algebraMap (HomogeneousLocalization.Away g f) (Localization.Away f))

theorem homogeneousAwayEvaluation_mk_cross {d : ℕ} (hfd : f ∈ g d)
    (k : ℕ) (p : S) (hp : p ∈ g (k • d)) :
    homogeneousAwayEvaluation g f φ hf (HomogeneousLocalization.Away.mk g hfd k p hp) *
        φ f ^ k = φ p := by
  have h := congrArg (IsLocalization.Away.lift f hf : Localization.Away f →+* A)
    (IsLocalization.mk'_spec (Localization.Away f) p (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f))
  simpa only [homogeneousAwayEvaluation, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', map_mul, IsLocalization.Away.lift_eq, map_pow] using h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.AwayEvaluation

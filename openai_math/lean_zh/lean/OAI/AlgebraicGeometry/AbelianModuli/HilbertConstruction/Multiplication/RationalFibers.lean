import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.RationalFiberFiniteMorphism
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CanonicalGraph.Quadratic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 有理纤维 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 极化阿贝尔簇上正整数倍映射的每个有理纤维都是有限的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))

theorem PolarizationData.PolarizedAbelianWithFullLevel.multiplication_rationalFiber_isFinite (n : ℕ) (hn : 0 < n)
    (a : Spec (.of K) ⟶ A.abelian.scheme.left) (ha : a ≫ A.abelian.scheme.hom = 𝟙 _) :
    IsFinite (Limits.pullback.snd (A.abelian.multiplication n).left a) := by
  have : IsClosedImmersion (a ≫ A.abelian.scheme.hom) :=
    ha.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of K))))
  have : IsClosedImmersion a := IsClosedImmersion.of_comp a A.abelian.scheme.hom
  exact Ample.RationalFiberFiniteMorphism.ample_pullback_rationalFiber_isFinite (A.abelian.multiplication n).left a A.graphBundle
    (A.graphBundle_multiplication_isAmple n hn)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

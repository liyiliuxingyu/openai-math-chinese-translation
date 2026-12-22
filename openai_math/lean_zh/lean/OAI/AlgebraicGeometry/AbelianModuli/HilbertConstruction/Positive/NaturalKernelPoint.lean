import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Positive.RationalKernelPoint
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Positive.RationalCommonDenominator
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 核中的自然数点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Positive.NaturalKernelPoint

noncomputable section

/-! 齐次有理系数线性方程组的正实数解给出正自然数解，
且所有方程仍精确成立。 -/
open scoped Classical _root_.Matrix
universe u

theorem rationalMatrix_positive_natural_kernel_point {ι κ : Type u} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (x : κ → ℝ)
    (hx : A.map (algebraMap ℚ ℝ) *ᵥ x = 0) (hxpos : ∀ i, 0 < x i) :
    ∃ a : κ → ℕ, (∀ i, 0 < a i) ∧ A *ᵥ (fun i => (a i : ℚ)) = 0 := by
  obtain ⟨q, hq, hqpos⟩ := RationalKernelPoint.rationalMatrix_positive_kernel_point A x hx hxpos
  obtain ⟨D, _, a, ha, hae⟩ := RationalCommonDenominator.positiveRationalVector_commonDenominator q hqpos
  refine ⟨a, ha, ?_⟩
  have he : (fun i => (a i : ℚ)) = (D : ℚ) • q := by
    funext i
    exact hae i
  rw [he, Matrix.mulVec_smul, hq, smul_zero]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Positive.NaturalKernelPoint

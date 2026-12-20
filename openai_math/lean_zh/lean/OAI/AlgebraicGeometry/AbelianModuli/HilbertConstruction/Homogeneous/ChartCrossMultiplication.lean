import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.SubalgebraChartEmbedding
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 坐标图中的交叉相乘 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.ChartCrossMultiplication

noncomputable section

/-! 多项式的交叉相乘恒等式在齐次 Proj 坐标图的
环境局部化环中成为精确的恒等式。 -/
universe u v
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable (S : Subalgebra R A) (g : ℕ → Submodule R S) [GradedAlgebra g] (f : S)

theorem homogeneousSubalgebraChartEmbedding_crossMultiply {d : ℕ}
    (hf : f ∈ g d) (x : S) (hx : x ∈ g d) (b c : A) (h : x.val * b = f.val * c) :
    SubalgebraChartEmbedding.homogeneousSubalgebraChartEmbedding S g f
        (HomogeneousLocalization.Away.mk g hf 1 x (by simpa only [one_nsmul] using hx)) *
        algebraMap A (Localization.Away f.val) b =
      algebraMap A (Localization.Away f.val) c := by
  rw [SubalgebraChartEmbedding.homogeneousSubalgebraChartEmbedding_mk]
  simp only [pow_one]
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm b, h]
  exact IsLocalization.mk'_mul_cancel_left c (⟨f.val, ⟨1, pow_one _⟩⟩ : Submonoid.powers f.val)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.ChartCrossMultiplication

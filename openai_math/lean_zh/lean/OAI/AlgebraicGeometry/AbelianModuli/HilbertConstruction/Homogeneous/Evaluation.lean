import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 求值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.Evaluation

noncomputable section

/-! 将射影坐标按同一比例缩放时齐次多项式的求值。 -/

open scoped BigOperators

universe u v

variable {R B : Type u} [CommRing R] [CommRing B] {ι : Type v}

/-- 将每个坐标按同一因子缩放，会使 d 次齐次多项式的值乘以该因子的 d 次幂。 -/
theorem homogeneousEvaluation_scale (c : R →+* B) (x : ι → B) (a : B)
    (p : MvPolynomial ι R) (d : ℕ) (hp : p.IsHomogeneous d) :
    MvPolynomial.eval₂Hom c (fun i => a * x i) p = a ^ d * MvPolynomial.eval₂Hom c x p := by
  classical
  change MvPolynomial.eval₂ c (fun i => a * x i) p = a ^ d * MvPolynomial.eval₂ c x p
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

/-- 用一个单位将坐标规范化，会使 d 次分子乘以该单位的负 d 次幂。 -/
theorem homogeneousEvaluation_normalize (c : R →+* B) (x : ι → B) (a : Bˣ)
    (p : MvPolynomial ι R) (d : ℕ) (hp : p.IsHomogeneous d) :
    MvPolynomial.eval₂Hom c (fun i => (↑a⁻¹ : B) * x i) p =
      (↑a⁻¹ : B) ^ d * MvPolynomial.eval₂Hom c x p :=
  homogeneousEvaluation_scale c x (↑a⁻¹ : B) p d hp

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.Evaluation

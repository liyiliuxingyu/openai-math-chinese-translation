import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.Evaluation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 分式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.Fractions

noncomputable section

/-! 当分母的值为单位时，齐次局部化中的函数的求值。 -/

universe u

variable {R B : Type u} [CommRing R] [CommRing B] {n : ℕ}

/-- 只要齐次分母的像可逆，就可以对齐次分式求值。 -/
def homogeneousFractionEvaluation (c : R →+* B) (v : Fin (n + 1) → B)
    (f : Projective.ProjectivePresentations.coordinateRing R n) (hf : IsUnit (MvPolynomial.eval₂Hom c v f)) :
    HomogeneousLocalization.Away (Projective.ProjectivePresentations.coordinateGrading R n) f →+* B :=
  (Localization.awayLift (MvPolynomial.eval₂Hom c v) f hf).comp
    (algebraMap (HomogeneousLocalization.Away (Projective.ProjectivePresentations.coordinateGrading R n) f) (Localization.Away f))

/-- 求值结果等于分子的值乘以所选分母逆元的相应次幂。 -/
theorem homogeneousFractionEvaluation_mk (c : R →+* B) (v : Fin (n + 1) → B)
    (f : Projective.ProjectivePresentations.coordinateRing R n) (hf : IsUnit (MvPolynomial.eval₂Hom c v f))
    (e : ℕ) (hfe : f ∈ Projective.ProjectivePresentations.coordinateGrading R n e) (d : ℕ)
    (p : Projective.ProjectivePresentations.coordinateRing R n) (hp : p ∈ Projective.ProjectivePresentations.coordinateGrading R n (d • e))
    (w : B) (hw : MvPolynomial.eval₂Hom c v f * w = 1) :
    homogeneousFractionEvaluation c v f hf
      (HomogeneousLocalization.Away.mk (Projective.ProjectivePresentations.coordinateGrading R n) hfe d p hp) =
        MvPolynomial.eval₂Hom c v p * w ^ d := by
  change (Localization.awayLift (MvPolynomial.eval₂Hom c v) f (isUnit_iff_exists_inv.mpr ⟨w, hw⟩))
    (Localization.mk p ⟨f ^ d, d, rfl⟩) = _
  exact Localization.awayLift_mk (MvPolynomial.eval₂Hom c v) f p w hw d

/-- 规范化的坐标图求值是分母的值为一的特例。 -/
theorem projectiveChartEvaluation_eq_fraction (c : R →+* B) (v : Fin (n + 1) → B)
    (i : Fin (n + 1)) (hi : v i = 1)
    (hf : IsUnit (MvPolynomial.eval₂Hom c v (MvPolynomial.X i))) :
    ProjectiveChart.Evaluation.projectiveChartEvaluation c v i hi = homogeneousFractionEvaluation c v (MvPolynomial.X i) hf := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.Fractions

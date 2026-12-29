import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated.QuotientBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 纤维 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated

noncomputable section

/-! 有限个指定的 Grassmann 簇的秩在每个域值纤维上恢复所保留的 Hilbert 函数。 -/

universe u v

variable {n B : ℕ} {r : ℕ → ℕ}

theorem GradedClassification.TruncatedGradedQuotientData.retained_hilbertFunction {K : Type u} [Field K]
    (D : GradedClassification.TruncatedGradedQuotientData K (Fin (n + 1)) B r) (d : Fin (B + 1)) :
    HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.hilbertFunction D.generatedIdeal.toIdeal d = r d := by
  have hr := (D.quotient d).rankAtStalk_eq (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
  rw [Module.rankAtStalk_eq_finrank_of_free] at hr
  change Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d ⧸
    Homogeneous.IdealIncidence.homogeneousDegreeRelations D.generatedIdeal d) = r d
  rw [D.generatedIdeal_degree]
  exact hr

theorem GradedClassification.TruncatedGradedQuotientData.fieldFiber_retained_hilbertFunction {R : Type u} [CommRing R]
    (D : GradedClassification.TruncatedGradedQuotientData R (Fin (n + 1)) B r)
    (K : Type v) [Field K] [Algebra R K] (d : Fin (B + 1)) :
    HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.hilbertFunction (HilbertScheme.Presentations.Graded.BaseChange.GradedHilbert.extendedHomogeneousIdeal (S := K) D.generatedIdeal).toIdeal d = r d := by
  rw [← D.baseChange_generatedIdeal K]
  exact (D.baseChange K).retained_hilbertFunction d

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubmersivePolynomialSplit
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 浸没表示中变量分拆的微分 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubmersiveSplitDifferential

noncomputable section

/-! 分拆多项式变量保持对所选雅可比变量的偏导数。 -/

universe u v w

variable (R : Type u) [CommRing R] {ι : Type v} {σ : Type w}
variable (m : σ → ι) (hm : Function.Injective m)

theorem submersivePolynomialSplit_pderiv (j : σ) (p : MvPolynomial ι R) :
    MvPolynomial.pderiv j (SubmersivePolynomialSplit.submersivePolynomialSplit R m hm p) =
      SubmersivePolynomialSplit.submersivePolynomialSplit R m hm (MvPolynomial.pderiv (m j) p) := by
  change MvPolynomial.pderiv j
    (MvPolynomial.sumAlgEquiv R σ (SubmersivePolynomialSplit.UnselectedVariables m)
      (MvPolynomial.rename (SubmersivePolynomialSplit.injectionSumComplementEquiv m hm).symm p)) =
    MvPolynomial.sumAlgEquiv R σ (SubmersivePolynomialSplit.UnselectedVariables m)
      (MvPolynomial.rename (SubmersivePolynomialSplit.injectionSumComplementEquiv m hm).symm (MvPolynomial.pderiv (m j) p))
  rw [MvPolynomial.pderiv_sumAlgEquiv]
  apply congrArg (MvPolynomial.sumAlgEquiv R σ (SubmersivePolynomialSplit.UnselectedVariables m))
  have h := MvPolynomial.pderiv_rename (SubmersivePolynomialSplit.injectionSumComplementEquiv m hm).symm.injective (m j) p
  rw [SubmersivePolynomialSplit.injectionSumComplementEquiv_symm_selected] at h
  exact h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubmersiveSplitDifferential

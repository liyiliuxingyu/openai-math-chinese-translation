import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Homogeneous.CoordinateBasis
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 线性完备性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.LinearCompleteness.StableHilbertCoverage

noncomputable section

/-! 在原来的系数环上，标准射影标架能够检测
每个一次齐次多项式。 -/

open _root_.MvPolynomial
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Homogeneous.CoordinateBasis.GradedHilbert
universe u
variable {R : Type u} [CommRing R] {n : ℕ}

theorem linearPolynomial_eq_zero_of_frame_values
    (p : HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n 1)
    (hp : ∀ i : Fin (n + 1),
      MvPolynomial.eval₂Hom (algebraMap R R) (Pi.single i 1) p.val = 0) : p = 0 := by
  classical
  have hspan : p.val ∈ Submodule.span R (Set.range (X : Fin (n + 1) → HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.CoordinateRing R n)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact p.property
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hspan
  have hzero (i : Fin (n + 1)) : c i = 0 := by
    have he : (MvPolynomial.aeval (Pi.single i (1 : R))) p.val = c i := by
      rw [← hc]
      simp only [map_sum, map_smul, aeval_X]
      simp [Pi.single_apply, eq_comm]
    exact he.symm.trans (hp i)
  apply Subtype.ext
  change p.val = 0
  rw [← hc]
  simp only [hzero, zero_smul, Finset.sum_const_zero]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.LinearCompleteness.StableHilbertCoverage

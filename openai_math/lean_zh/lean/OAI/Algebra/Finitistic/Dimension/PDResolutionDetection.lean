import OAI.Algebra.Finitistic.Dimension.PDLowerBound
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
variable (M : PDMinimal.FiniteModule k A)

theorem bounded_residueTor_of_finite_pd
    (h : ∃ b : ℕ, HasProjectiveDimensionLE M.cat b) :
    ∃ b : ℕ, ∀ n, b < n → IsZero (Tor (k := k) (Residue (A := A)) M.cat n) := by
  obtain ⟨b, hb⟩ := h
  have : HasProjectiveDimensionLT M.cat (b+1) := hb
  refine ⟨b, fun n hn => tor_zero_of_pdLT (Residue (A := A)) M n ?_⟩
  exact hasProjectiveDimensionLT_of_ge M.cat (b+1) n (by omega)

/-- 投射维数有限等价于实际的剩余 Tor 有界。 -/
theorem finite_pd_iff_bounded_residueTor :
    projectiveDimension M.cat ≠ ⊤ ↔
      ∃ b : ℕ, ∀ n, b < n → IsZero (Tor (k := k) (Residue (A := A)) M.cat n) := by
  rw [projectiveDimension_ne_top_iff]
  exact ⟨bounded_residueTor_of_finite_pd M, finite_pd_of_bounded_residueTor M⟩

/-- 上界检测判据可使用任意实际的投射解消，其中包括
已经证明正合且各项投射的 bar 解消。 -/
theorem finite_pd_of_resolution
    (P : ProjectiveResolution M.cat)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      (((tensorFunctor k A (Residue (A := A))).mapHomologicalComplex _).obj P.complex |>.homology n)) :
    projectiveDimension M.cat < ⊤ := by
  apply projectiveDimension_lt_top_of_bounded_residueTor M
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun n hn => (hb n hn).of_iso
    (P.isoLeftDerivedObj (tensorFunctor k A (Residue (A := A))) n)⟩

variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]

/-- 下界检测判据也可使用任意实际的投射解消。
非零类可以来自 bar 分解的某个直和项。 -/
theorem lower_bound_of_resolution (P : ProjectiveResolution M.cat) (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero (((tensorFunctor k A U).mapHomologicalComplex _).obj P.complex |>.homology n)) :
    r ≤ projectiveDimension M.cat := by
  apply lower_bound_of_nonzero_Tor U M r n hrn
  intro hz
  exact h (hz.of_iso (P.isoLeftDerivedObj (tensorFunctor k A U) n).symm)
end LittleFinitistic.PDTensor

end

end OAI

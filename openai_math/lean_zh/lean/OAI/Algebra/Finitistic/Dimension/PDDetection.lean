import OAI.Algebra.Finitistic.Dimension.PDTor
import OAI.Algebra.Finitistic.Dimension.PDResidueTensor
import OAI.Algebra.Finitistic.Dimension.PDDimension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- 利用 Nakayama 引理，通过与实际根商模作张量积来检测零模。 -/
theorem residueTensor_subsingleton_iff
    (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [Module.Finite A N] :
    Subsingleton (BalancedTensor.Tensor k A (Residue (A := A)) N) ↔ Subsingleton N := by
  constructor
  · intro h
    by_contra hn
    have : Nontrivial N := not_subsingleton_iff_nontrivial.mp hn
    have := residueTensor_nontrivial (k := k) (A := A) N
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (BalancedTensor.Tensor k A (Residue (A := A)) N)
    exact hxy (h.elim x y)
  · intro h
    have := h
    infer_instance

variable [FiniteDimensional k A] (M : PDMinimal.FiniteModule k A)

/-- 对半单商模 S，第 n 个 Tor 为零，当且仅当构造出的极小投射解消的
第 n 项为零。 -/
theorem residueTor_zero_iff_term (n : ℕ) :
    IsZero (Tor (k := k) (Residue (A := A)) M.cat n) ↔
      Subsingleton (PDMinimal.term M n) := by
  let e := torIsoTerm (Residue (A := A)) M residue_annihilated n
  rw [e.isZero_iff]
  change IsZero (ModuleCat.of k (BalancedTensor.Tensor k A (Residue (A := A))
    (ScalarModule k A (PDMinimal.term M n).cat))) ↔ _
  rw [ModuleCat.isZero_iff_subsingleton]
  have : Module.Finite A (ScalarModule k A (PDMinimal.term M n).cat) :=
    show Module.Finite A (PDMinimal.term M n) from inferInstance
  exact residueTensor_subsingleton_iff (k := k) (ScalarModule k A (PDMinimal.term M n).cat)

/-- 对于给定的有限维代数，其上有限维模的投射维数
可由该模与 A/rad A 的导出张量积检测。
这里没有假定检测定理，而是在证明中构造了极小解消。 -/
theorem pdLE_iff_residueTor_zero (n : ℕ) :
    HasProjectiveDimensionLE M.cat n ↔
      IsZero (Tor (k := k) (Residue (A := A)) M.cat (n+1)) := by
  rw [PDMinimal.pdLE_iff_term_zero, residueTor_zero_iff_term]

/-- cor:pd-detection 中用于推出投射维数有限的蕴含关系。 -/
theorem finite_pd_of_bounded_residueTor
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero (Tor (k := k) (Residue (A := A)) M.cat n)) :
    ∃ b : ℕ, HasProjectiveDimensionLE M.cat b := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, (pdLE_iff_residueTor_zero M b).mpr (hb (b+1) (by omega))⟩

/-- 结论使用 mathlib 中实际定义的数值投射维数。 -/
theorem projectiveDimension_le_of_residueTor_zero (n : ℕ)
    (h : IsZero (Tor (k := k) (Residue (A := A)) M.cat (n+1))) :
    projectiveDimension M.cat ≤ n :=
  (projectiveDimension_le_iff _ _).mpr ((pdLE_iff_residueTor_zero M n).mpr h)
end LittleFinitistic.PDTensor

end

end OAI

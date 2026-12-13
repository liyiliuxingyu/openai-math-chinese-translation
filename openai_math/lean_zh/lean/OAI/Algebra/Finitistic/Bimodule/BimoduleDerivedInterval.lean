import OAI.Algebra.Finitistic.Bimodule.BimoduleDerivedFunctor
import OAI.Algebra.Finitistic.Rectification.InducedRectification
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u

/-- 实际右复形次数的有限区间，包含两个端点。 -/
def intervalDegrees (lo hi : ℤ) (i : Fin ((hi-lo).toNat+1)) : ℤ := lo + i.val

theorem intervalDegrees_strictMono (lo hi : ℤ) : StrictMono (intervalDegrees lo hi) := by
  intro i j hij
  change lo + (i.val : ℤ) < lo + (j.val : ℤ)
  change i.val < j.val at hij
  omega

/-- 支撑区间内的每个次数都实际出现在有限总复形中。 -/
theorem intervalDegrees_covers (lo hi n : ℤ) (hn : lo ≤ n ∧ n ≤ hi) :
    ∃ i, intervalDegrees lo hi i = n := by
  refine ⟨⟨(n-lo).toNat,by omega⟩,?_⟩
  dsimp [intervalDegrees]
  omega

variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable (P : BiComplex k B)
variable [∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) n)]

/-- 在选定支撑区间上的原生 B-模值导出张量积总复形。 -/
abbrev derivedInterval (lo hi : ℤ) :=
  derived k B P (intervalDegrees lo hi) (intervalDegrees_strictMono lo hi)

omit [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
  [∀ n, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) n)] in
/-- 有界性保证这个有限总复形包含右复形中每个非零项所在的次数。 -/
theorem outside_interval_isZero (lo hi : ℤ)
    (hP : ∀ n, n < lo ∨ hi < n → IsZero (P.X n)) (n : ℤ)
    (hn : ∀ i, intervalDegrees lo hi i ≠ n) : IsZero (P.X n) := by
  apply hP n
  by_contra h
  have hbounds : lo ≤ n ∧ n ≤ hi := by omega
  obtain ⟨i,hi⟩ := intervalDegrees_covers lo hi n hbounds
  exact hn i hi
end LittleFinitistic.BimoduleTotal

end

end OAI

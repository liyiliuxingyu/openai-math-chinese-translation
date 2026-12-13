module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# 元组生成的代数闭包

给定一个元组，其中存在一个代数无关的子元组，它生成的相对代数闭包
与原元组生成的相同。取相对代数闭包与
限制标量可交换。
-/

public section

namespace OAI.FieldTheory

open Set Function IntermediateField

section

variable {ι : Type*} (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]

/-- 输入元组有一个子元组，是其相对代数闭包的一组超越基。 -/
theorem exists_subtuple_basis (x : ι → E) :
    ∃ s : Set ι, AlgebraicIndependent F (s.domRestrict x) ∧
      (adjoin F (range (s.domRestrict x))).acl = (adjoin F (range x)).acl := by
  obtain ⟨t, hsub, hi, span⟩ := exists_basis_subset F (range x)
  obtain ⟨s, rfl, hj⟩ := exists_image_eq_injOn_of_subset_range hsub
  refine ⟨s, (algebraicIndependent_image hj).mpr hi, ?_⟩
  rw [range_domRestrict]
  apply le_antisymm (acl_mono (adjoin.mono _ _ _ hsub))
  exact acl_le_acl.mpr (adjoin_le_iff.mpr span)

/-- 有限元组情形下相应的坐标选取。 -/
theorem exists_subtuple_basis_fin [Finite ι] (x : ι → E) :
    ∃ (n : ℕ) (p : Fin n → ι), Injective p ∧ AlgebraicIndependent F (x ∘ p) ∧
      (adjoin F (range (x ∘ p))).acl = (adjoin F (range x)).acl := by
  obtain ⟨s, hi, h⟩ := exists_subtuple_basis F x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨_, Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective,
    hi.comp _ e.symm.injective, ?_⟩
  rw [← Function.comp_assoc, e.symm.surjective.range_comp]
  exact h

end

/-- 限制常数域与取相对
代数闭包可交换。 -/
theorem acl_restrictScalars (F : Type*) [Field F] {k E : Type*}
    [Field k] [Field E] [Algebra F k] [Algebra F E] [Algebra k E]
    [IsScalarTower F k E] (L : IntermediateField k E) :
    (L.restrictScalars F).acl = L.acl.restrictScalars F :=
  rfl

end OAI.FieldTheory

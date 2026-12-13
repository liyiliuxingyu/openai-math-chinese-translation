import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 标量作用下模的底层群 -/

namespace OAI.Algebra.Modules.ScalarModuleUnderlyingGroup

noncomputable section

/-! 诱导的标量作用保持底层加法群不变。 -/
open _root_.CategoryTheory
universe u
theorem addGroupOfCarrier (A : AddCommGrpCat.{u}) : AddCommGrpCat.of A = A := by
  cases A
  rfl

theorem scalarModuleUnderlyingGroup
    {R S : Type u} [CommRing R] [CommRing S] (c : R →+* S)
    (A : AddCommGrpCat.{u}) (φ : S →+* End A) :
    (forget₂ (ModuleCat R) AddCommGrpCat).obj
      ((ModuleCat.restrictScalars c).obj (ModuleCat.mkOfSMul φ)) = A := by
  cases A
  rfl
theorem scalarModuleUnderlyingGroup_smul
    {R S : Type u} [CommRing R] [CommRing S] (c : R →+* S)
    (A : AddCommGrpCat.{u}) (φ : S →+* End A) (r : R) :
    ((ModuleCat.restrictScalars c).obj (ModuleCat.mkOfSMul φ)).smul r ≫
      eqToHom ((scalarModuleUnderlyingGroup c A φ).trans (addGroupOfCarrier A).symm) =
    eqToHom ((scalarModuleUnderlyingGroup c A φ).trans (addGroupOfCarrier A).symm) ≫
      AddCommGrpCat.ofHom (φ (c r)).hom := by
  cases A
  rfl

end

end OAI.Algebra.Modules.ScalarModuleUnderlyingGroup

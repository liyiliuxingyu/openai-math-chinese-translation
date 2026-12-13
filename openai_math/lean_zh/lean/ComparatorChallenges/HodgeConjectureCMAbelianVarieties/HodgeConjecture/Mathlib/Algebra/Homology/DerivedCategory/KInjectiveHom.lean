/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexPrecomp

import HodgeConjecture.Mathlib.Algebra.Homology.Notation

namespace OAI.Algebra.Homology.DerivedCategoryInjectiveHom

open _root_.CategoryTheory
open _root_.CochainComplex

/-!
# 导出范畴中以 K-内射复形为靶的态射

当复形 `L` 是 K-内射的时，导出范畴中的态射 `K → L[n]` 可表示为链映射的
同伦类，即 Hom 复形的上同调类。
-/

noncomputable section

open _root_.CategoryTheory Limits

universe u v

namespace CategoryTheory
open _root_.CategoryTheory

/-- 在预加性范畴中，设 `eA : A ≅ A'` 和 `eB : B ≅ B'` 是同构。这个加性
等价将 `f : A → B` 映到 `eB ∘ f ∘ eA⁻¹ : A' → B'`。 -/
def isoHomCongrAddEquiv
    {C : Type u} [Category.{v} C] [Preadditive C]
    {A B A' B' : C} (eA : A ≅ A') (eB : B ≅ B') :
    (A ⟶ B) ≃+ (A' ⟶ B') where
  toEquiv := Iso.homCongr eA eB
  map_add' f g := by simp [Iso.homCongr]

@[simp]
lemma isoHomCongrAddEquiv_apply
    {C : Type u} [Category.{v} C] [Preadditive C]
    {A B A' B' : C} (eA : A ≅ A') (eB : B ≅ B') (f : A ⟶ B) :
    isoHomCongrAddEquiv eA eB f = eA.inv ≫ f ≫ eB.hom := rfl

end CategoryTheory

namespace CochainComplex
open _root_.CochainComplex

/-- 设 `K` 和 `L` 是阿贝尔范畴中以整数为指标的上链复形，且 `L`
是 K-内射的。设 `n` 为整数。这个加性等价把 `Hom_D(K, L[n])`
与 Hom 复形中模去上边界的 `n` 次上闭链等同起来，亦即与链映射 `K →
L[n]` 模去链同伦所得的群等同起来。 -/
def kInjectiveDerivedHomAddEquivCohomologyClass
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    (K L : CochainComplex C ℤ) [L.IsKInjective] (n : ℤ) :
    ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) n ≃+
      CochainComplex.HomComplex.CohomologyClass K L n :=
  let qSource : DerivedCategory.Q.obj K ≅
      DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient C ℤᵘᵖ).obj K) :=
    (DerivedCategory.quotientCompQhIso C).symm.app K
  let qTarget : (DerivedCategory.Q.obj L)⟦n⟧ ≅
      DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient C ℤᵘᵖ).obj (L⟦n⟧)) :=
    (DerivedCategory.Q.commShiftIso n).symm.app L ≪≫
      (DerivedCategory.quotientCompQhIso C).symm.app (L⟦n⟧)
  let eDerived : ShiftedHom (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj L) n ≃+
      (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C ℤᵘᵖ).obj K) ⟶
        DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C ℤᵘᵖ).obj (L⟦n⟧))) :=
    _root_.OAI.Algebra.Homology.DerivedCategoryInjectiveHom.CategoryTheory.isoHomCongrAddEquiv qSource qTarget
  let qhMap :
      (((HomotopyCategory.quotient C ℤᵘᵖ).obj K ⟶
          (HomotopyCategory.quotient C ℤᵘᵖ).obj (L⟦n⟧))) →+
        (DerivedCategory.Qh.obj
            ((HomotopyCategory.quotient C ℤᵘᵖ).obj K) ⟶
          DerivedCategory.Qh.obj
            ((HomotopyCategory.quotient C ℤᵘᵖ).obj (L⟦n⟧))) :=
    { toFun := DerivedCategory.Qh.map
      map_zero' := by simp
      map_add' f g := by rw [Functor.map_add] }
  let eQh :
      (((HomotopyCategory.quotient C ℤᵘᵖ).obj K ⟶
          (HomotopyCategory.quotient C ℤᵘᵖ).obj (L⟦n⟧))) ≃+
        (DerivedCategory.Qh.obj
            ((HomotopyCategory.quotient C ℤᵘᵖ).obj K) ⟶
          DerivedCategory.Qh.obj
            ((HomotopyCategory.quotient C ℤᵘᵖ).obj (L⟦n⟧))) :=
    AddEquiv.ofBijective qhMap
      (by
        let h := CochainComplex.IsKInjective.Qh_map_bijective
          ((HomotopyCategory.quotient C ℤᵘᵖ).obj K) (L⟦n⟧)
        exact ⟨fun _ _ hfg ↦ h.injective hfg, h.surjective⟩)
  eDerived.trans <| eQh.symm.trans <|
    CochainComplex.HomComplex.CohomologyClass.homAddEquiv.symm

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk
    (K L : CochainComplex C ℤ) [L.IsKInjective] (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle K L n) :
    (kInjectiveDerivedHomAddEquivCohomologyClass K L n).symm
      (CochainComplex.HomComplex.CohomologyClass.mk z) =
    ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)
      DerivedCategory.Q := by
  dsimp [kInjectiveDerivedHomAddEquivCohomologyClass, _root_.OAI.Algebra.Homology.DerivedCategoryInjectiveHom.CategoryTheory.isoHomCongrAddEquiv, ShiftedHom.map]
  rw [CochainComplex.HomComplex.CohomologyClass.toHom_mk]
  have h := (DerivedCategory.quotientCompQhIso C).hom.naturality
    (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 这一对应关于源复形是自然的。 -/
lemma kInjectiveDerivedHomAddEquivCohomologyClass_precomp
    {A A' : CochainComplex C ℤ} (g : A' ⟶ A) (L : CochainComplex C ℤ) [L.IsKInjective] (n : ℤ)
    (x : ShiftedHom (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj L) n) :
    kInjectiveDerivedHomAddEquivCohomologyClass A' L n (DerivedCategory.Q.map g ≫ x) =
      _root_.OAI.Algebra.Homology.HomComplexPrecomp.CochainComplex.HomComplex.precompClass g L n
        (kInjectiveDerivedHomAddEquivCohomologyClass A L n x) := by
  apply (kInjectiveDerivedHomAddEquivCohomologyClass A' L n).symm.injective
  rw [AddEquiv.symm_apply_apply]
  obtain ⟨x, rfl⟩ := (kInjectiveDerivedHomAddEquivCohomologyClass A L n).symm.surjective x
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [AddEquiv.apply_symm_apply, _root_.OAI.Algebra.Homology.HomComplexPrecomp.CochainComplex.HomComplex.precompClass_mk,
    kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk,
    kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk,
    CochainComplex.HomComplex.Cocycle.equivHomShift_symm_precomp]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

end CochainComplex

end

end OAI.Algebra.Homology.DerivedCategoryInjectiveHom

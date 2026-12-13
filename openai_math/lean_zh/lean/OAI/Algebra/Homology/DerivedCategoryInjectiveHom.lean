/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
This file has been modified.
-/
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import OAI.Algebra.Homology.HomComplexPrecomp
import OAI.Algebra.Homology.Notation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 导出范畴中到内射复形的 Hom -/

namespace OAI.Algebra.Homology.DerivedCategoryInjectiveHom

noncomputable section

open _root_.CategoryTheory
open _root_.CochainComplex

/-!
# 导出范畴中以 K-内射复形为目标的态射

对 K-内射复形 `L`，导出范畴中的态射 `K → L[n]` 就是链映射模去
同伦所得的类，即 Hom 复形的上同调类。
-/

open Limits

universe u v

namespace CategoryTheory

/-- 在预加性范畴中，设 `eA: A ≅ A'` 和 `eB: B ≅ B'` 为同构。这个加法群
同构将 `f: A → B` 映到 `eB ∘ f ∘ eA⁻¹: A' → B'`。 -/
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

/-- 设 `K` 和 `L` 是阿贝尔范畴中以整数为指标的上链复形，其中 `L`
为 K-内射复形，并设 `n` 为整数。这个加法群同构将 `Hom_D(K, L[n])`
等同于 Hom 复形的 `n` 次上闭链模去上边界所得的商群，等价地，也就是链映射 `K →
L[n]` 模去链同伦所得的群。 -/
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
    CategoryTheory.isoHomCongrAddEquiv qSource qTarget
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
  dsimp [kInjectiveDerivedHomAddEquivCohomologyClass, CategoryTheory.isoHomCongrAddEquiv, ShiftedHom.map]
  rw [CochainComplex.HomComplex.CohomologyClass.toHom_mk]
  have h := (DerivedCategory.quotientCompQhIso C).hom.naturality
    (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 这一等同关于源复形具有自然性。 -/
lemma kInjectiveDerivedHomAddEquivCohomologyClass_precomp
    {A A' : CochainComplex C ℤ} (g : A' ⟶ A) (L : CochainComplex C ℤ) [L.IsKInjective] (n : ℤ)
    (x : ShiftedHom (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj L) n) :
    kInjectiveDerivedHomAddEquivCohomologyClass A' L n (DerivedCategory.Q.map g ≫ x) =
      HomComplexPrecomp.CochainComplex.HomComplex.precompClass g L n
        (kInjectiveDerivedHomAddEquivCohomologyClass A L n x) := by
  apply (kInjectiveDerivedHomAddEquivCohomologyClass A' L n).symm.injective
  rw [AddEquiv.symm_apply_apply]
  obtain ⟨x, rfl⟩ := (kInjectiveDerivedHomAddEquivCohomologyClass A L n).symm.surjective x
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [AddEquiv.apply_symm_apply, HomComplexPrecomp.CochainComplex.HomComplex.precompClass_mk,
    kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk,
    kInjectiveDerivedHomAddEquivCohomologyClass_symm_mk,
    CochainComplex.HomComplex.Cocycle.equivHomShift_symm_precomp]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

end CochainComplex

end

end OAI.Algebra.Homology.DerivedCategoryInjectiveHom

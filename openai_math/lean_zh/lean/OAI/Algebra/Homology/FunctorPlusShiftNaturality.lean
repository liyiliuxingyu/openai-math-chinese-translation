/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
This file has been modified.
-/
import OAI.Algebra.Homology.Notation
import OAI.Algebra.Homology.DerivedFunctorPlusNaturality
import OAI.Algebra.Homology.DerivedFunctorPlusShift
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 下有界函子移位的自然性 -/

namespace OAI.Algebra.Homology.FunctorPlusShiftNaturality.CategoryTheory.NatTrans

noncomputable section

open _root_.CategoryTheory
open _root_.CategoryTheory.NatTrans

/-!
# 导出自然变换与移位的相容性

系数映射诱导的变换与相干移位
可交换。比较定向对偶前后扩大支撑的操作时需要这一点。
先在复形上证明该相容性，再通过内射解消
比较使之下降。
-/

section Detect

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
  (A : Type*) [AddMonoid A] [HasShift B A] [HasShift C A] [HasShift D A]

/-- 可以在与本质满函子预复合后检验移位相容性。 -/
lemma commShift_of_whiskerLeft (L : B ⥤ C) [L.EssSurj] [L.CommShift A]
    {F G : C ⥤ D} [F.CommShift A] [G.CommShift A] (α : F ⟶ G)
    [CommShift (Functor.whiskerLeft L α) A] : CommShift α A where
  shift_comm a := by
    let τ := (F.commShiftIso a).hom ≫ Functor.whiskerRight α _
    let τ' := Functor.whiskerLeft _ α ≫ (G.commShiftIso a).hom
    have h (X : B) : τ.app (L.obj X) = τ'.app (L.obj X) := by
      have h := shift_app_comm (Functor.whiskerLeft L α) a X
      simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app,
        Category.assoc] at h
      rw [← α.naturality_assoc] at h
      exact (cancel_epi (F.map ((L.commShiftIso a).hom.app X))).1 h
    ext Y : 2
    rw [← cancel_epi ((shiftFunctor C a ⋙ F).map (L.objObjPreimageIso Y).hom),
      τ.naturality, τ'.naturality, h]

/-- 可以在与忠实函子后复合后检验移位相容性。 -/
lemma commShift_of_whiskerRight (L : C ⥤ D) [L.Faithful] [L.CommShift A]
    {F G : B ⥤ C} [F.CommShift A] [G.CommShift A] (α : F ⟶ G)
    [CommShift (Functor.whiskerRight α L) A] : CommShift α A where
  shift_comm a := by
    ext X : 2
    apply L.map_injective
    apply (cancel_mono ((L.commShiftIso a).hom.app (G.obj X))).1
    have h := shift_app_comm (Functor.whiskerRight α L) a X
    simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerRight_app,
      Category.assoc] at h
    rw [← L.commShiftIso_hom_naturality] at h
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, L.map_comp, Category.assoc] using h

end Detect

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 逐项的系数变换与上同调移位可交换。 -/
instance mapCochainComplexCommShift : CommShift (α.mapHomologicalComplex ℤᵘᵖ) ℤ where
  shift_comm a := by
    ext K i
    simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 在同伦范畴上诱导的变换仍保持移位。 -/
instance mapHomotopyCategoryCommShift : CommShift (α.mapHomotopyCategory ℤᵘᵖ) ℤ := by
  have h : Functor.whiskerLeft (HomotopyCategory.quotient C ℤᵘᵖ)
      (α.mapHomotopyCategory ℤᵘᵖ) =
      (F.mapHomotopyCategoryFactors ℤᵘᵖ).hom ≫
        Functor.whiskerRight (α.mapHomologicalComplex ℤᵘᵖ)
          (HomotopyCategory.quotient D ℤᵘᵖ) ≫
        (G.mapHomotopyCategoryFactors ℤᵘᵖ).inv := by
    ext K
    simp [Functor.mapHomotopyCategoryFactors, mapHomotopyCategory]
    exact (Category.id_comp _).symm
  have : CommShift (Functor.whiskerLeft (HomotopyCategory.quotient C ℤᵘᵖ)
      (α.mapHomotopyCategory ℤᵘᵖ)) ℤ := by
    rw [h]
    infer_instance
  exact commShift_of_whiskerLeft ℤ (HomotopyCategory.quotient C ℤᵘᵖ) _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 限制到下有界同伦复形保持移位相容性。 -/
instance mapHomotopyCategoryPlusCommShift : CommShift (DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus α) ℤ := by
  let eF : F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
      HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory ℤᵘᵖ :=
    (HomotopyCategory.plus D).liftCompιIso _ _
  let eG : G.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
      HomotopyCategory.Plus.ι C ⋙ G.mapHomotopyCategory ℤᵘᵖ :=
    (HomotopyCategory.plus D).liftCompιIso _ _
  have : CommShift eF.hom ℤ := by dsimp [eF]; infer_instance
  have : CommShift eG.hom ℤ := by dsimp [eG]; infer_instance
  have h : Functor.whiskerRight (DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus α) (HomotopyCategory.Plus.ι D) =
      eF.hom ≫ Functor.whiskerLeft (HomotopyCategory.Plus.ι C)
        (α.mapHomotopyCategory ℤᵘᵖ) ≫ eG.inv := by
    ext K
    simp [eF, eG, DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus, ObjectProperty.liftCompιIso]
    exact (Category.id_comp _).symm
  have : CommShift (Functor.whiskerRight (DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus α)
      (HomotopyCategory.Plus.ι D)) ℤ := by
    rw [h]
    infer_instance
  exact commShift_of_whiskerRight ℤ (HomotopyCategory.Plus.ι D) _

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 在内射复形上，导出变换就是逐项映射
经典范的导出单位同构共轭所得的变换。 -/
theorem rightDerivedFunctorPlus_onInjectives :
    Functor.whiskerLeft (DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C)
        (DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus α) =
      (DerivedFunctorPlusShift.CategoryTheory.Functor.rightDerivedFunctorPlusOnInjectivesIso F).hom ≫
        Functor.whiskerLeft (InjectiveObject.ι C).mapHomotopyCategoryPlus
          (Functor.whiskerRight (DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus α) DerivedCategory.Plus.Qh) ≫
        (DerivedFunctorPlusShift.CategoryTheory.Functor.rightDerivedFunctorPlusOnInjectivesIso G).inv := by
  ext K : 2
  simp [DerivedFunctorPlusShift.CategoryTheory.Functor.rightDerivedFunctorPlusOnInjectivesIso,
    DerivedFunctorPlusShift.CategoryTheory.Functor.rightDerivedFunctorPlusOnInjectivesUnit,
    DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 由上文证明的系数映射的逐项移位相容性，推出导出变换
与相干移位的相容性。 -/
instance rightDerivedFunctorPlusCommShift : CommShift (DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus α) ℤ := by
  have : CommShift (Functor.whiskerLeft (DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C)
      (DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus α)) ℤ := by
    rw [rightDerivedFunctorPlus_onInjectives]
    infer_instance
  exact commShift_of_whiskerLeft ℤ (DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C) _

end

end OAI.Algebra.Homology.FunctorPlusShiftNaturality.CategoryTheory.NatTrans

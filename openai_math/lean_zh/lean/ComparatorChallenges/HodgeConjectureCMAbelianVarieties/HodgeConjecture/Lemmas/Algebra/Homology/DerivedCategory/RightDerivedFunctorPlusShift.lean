/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Shift.Localization

namespace OAI.Algebra.Homology.DerivedFunctorPlusShift

open _root_.CategoryTheory
open _root_.CategoryTheory.Functor
open _root_.HomotopyCategory
open _root_.HomotopyCategory.Plus

/-!
# 有下界的右导出函子的相干平移

由内射对象组成的有下界复形的同伦范畴等价于
有下界的导出范畴。右导出函子的单位自然变换
在此范畴上成为同构。借助 Mathlib 的局部化构造，
可沿这个等价将相干平移下降。所有源范畴和目标范畴
均明确标出有界性条件。
-/

noncomputable section

open _root_.CategoryTheory

namespace HomotopyCategory
namespace Plus

variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]

/-- 由内射对象组成的有下界复形的同伦范畴映到
有下界的导出范畴。 -/
def injectiveToDerived :
    HomotopyCategory.Plus (InjectiveObject C) ⥤ DerivedCategory.Plus C :=
  (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

instance : (injectiveToDerived C).CommShift ℤ :=
  inferInstanceAs
    (((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh).CommShift ℤ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma injectiveToDerived_map_bijective
    (K L : HomotopyCategory.Plus (InjectiveObject C)) :
    Function.Bijective ((injectiveToDerived C).map : (K ⟶ L) → _) := by
  let incl := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  have hL : CochainComplex.IsKInjective (incl.obj L).obj.as := by
    obtain ⟨n, hn⟩ : CochainComplex.plus C (incl.obj L).obj.as := by
      have h := (incl.obj L).property
      rwa [← HomotopyCategory.plus_quotient_obj_iff]
    exact CochainComplex.isKInjective_of_injective _ n
  exact (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
    (incl.obj K) (incl.obj L) hL).comp ⟨incl.map_injective, incl.map_surjective⟩

instance : (injectiveToDerived C).Full where
  map_surjective := (injectiveToDerived_map_bijective C _ _).surjective

instance : (injectiveToDerived C).Faithful where
  map_injective {K L} {_f _g} h := (injectiveToDerived_map_bijective C K L).injective h

variable [EnoughInjectives C]

instance : (injectiveToDerived C).EssSurj := by
  dsimp only [injectiveToDerived]
  infer_instance

instance : (injectiveToDerived C).IsEquivalence := { }

instance : (injectiveToDerived C).IsLocalization
    (MorphismProperty.isomorphisms (HomotopyCategory.Plus (InjectiveObject C))) :=
  Functor.IsLocalization.of_isEquivalence _ _ (by rfl)

omit [HasDerivedCategory C] in
/-- 若一个函子将拟同构变为同构，则以它为目标的自然变换由
其在有下界的内射复形上的取值确定。 -/
lemma natTrans_ext_on_injectives {H : Type*} [Category* H]
    {F G : HomotopyCategory.Plus C ⥤ H}
    (hG : (HomotopyCategory.Plus.quasiIso C).IsInvertedBy G)
    {α β : F ⟶ G}
    (h : ∀ K : HomotopyCategory.Plus (InjectiveObject C),
      α.app ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K) =
        β.app ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)) : α = β := by
  ext K : 2
  let r := Classical.arbitrary ((HomotopyCategory.Plus.localizerMorphism C).RightResolution K)
  have : IsIso (G.map r.w) := hG r.w r.hw
  rw [← cancel_mono (G.map r.w), ← α.naturality, ← β.naturality, h]

end Plus
end HomotopyCategory

namespace CategoryTheory
open _root_.CategoryTheory
namespace Functor
open _root_.CategoryTheory
open _root_.CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

/-- 将 `F` 逐项应用于有下界的内射复形，随后
转入导出范畴。 -/
def rightDerivedFunctorPlusOnInjectives :
    HomotopyCategory.Plus (InjectiveObject C) ⥤ DerivedCategory.Plus D :=
  (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙
    F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

instance : (rightDerivedFunctorPlusOnInjectives F).CommShift ℤ :=
  inferInstanceAs
    (((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).CommShift ℤ)

/-- 将右导出函子的单位自然变换限制到内射复形。 -/
def rightDerivedFunctorPlusOnInjectivesUnit :
    (rightDerivedFunctorPlusOnInjectives F) ⟶
      _root_.OAI.Algebra.Homology.DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C ⋙ F.rightDerivedFunctorPlus :=
  whiskerLeft (InjectiveObject.ι C).mapHomotopyCategoryPlus
      F.rightDerivedFunctorPlusUnith ≫
    (Functor.associator _ _ _).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance : IsIso (rightDerivedFunctorPlusOnInjectivesUnit F) := by
  have h (K : HomotopyCategory.Plus (InjectiveObject C)) :
      IsIso (F.rightDerivedFunctorPlusUnith.app
        ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)) :=
    (HomotopyCategory.Plus.localizerMorphism_derives
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)).isIso_of_isRightDerivedFunctor
        F.rightDerivedFunctorPlusUnith K
  let _ : ∀ K, IsIso ((rightDerivedFunctorPlusOnInjectivesUnit F).app K) := fun K => by
    simpa only [rightDerivedFunctorPlusOnInjectivesUnit, NatTrans.comp_app,
      whiskerLeft_app, Functor.associator_inv_app, Category.comp_id] using h K
  exact NatIso.isIso_of_isIso_app _

/-- 典范的内射解消比较。 -/
def rightDerivedFunctorPlusOnInjectivesIso :
    _root_.OAI.Algebra.Homology.DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C ⋙ F.rightDerivedFunctorPlus ≅
      (rightDerivedFunctorPlusOnInjectives F) :=
  (asIso (rightDerivedFunctorPlusOnInjectivesUnit F)).symm

instance rightDerivedFunctorPlusInjectiveLifting :
    Localization.Lifting (_root_.OAI.Algebra.Homology.DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C)
      (MorphismProperty.isomorphisms (HomotopyCategory.Plus (InjectiveObject C)))
      (rightDerivedFunctorPlusOnInjectives F) F.rightDerivedFunctorPlus :=
  ⟨(rightDerivedFunctorPlusOnInjectivesIso F)⟩

/-- 有下界的右导出函子与相干平移的相容性。
其中关于零和加法的相干律由局部化从复形层面逐项给出的
平移相容性继承而来。 -/
instance rightDerivedFunctorPlusCommShift : F.rightDerivedFunctorPlus.CommShift ℤ :=
  Functor.commShiftOfLocalization (_root_.OAI.Algebra.Homology.DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C)
    (MorphismProperty.isomorphisms (HomotopyCategory.Plus (InjectiveObject C))) ℤ
    (rightDerivedFunctorPlusOnInjectives F) F.rightDerivedFunctorPlus

/-- 内射解消比较与相干平移相容，这一条件使它与
导出函子的单位自然变换相对应。 -/
instance rightDerivedFunctorPlusOnInjectivesIso_commShift :
    NatTrans.CommShift (rightDerivedFunctorPlusOnInjectivesIso F).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization
    (_root_.OAI.Algebra.Homology.DerivedFunctorPlusShift.HomotopyCategory.Plus.injectiveToDerived C)
    (MorphismProperty.isomorphisms (HomotopyCategory.Plus (InjectiveObject C))) ℤ
    (rightDerivedFunctorPlusOnInjectives F) F.rightDerivedFunctorPlus

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 限制到内射复形后，与导出函子的单位自然变换相容。 -/
instance rightDerivedFunctorPlusUnit_whiskerLeft_injectives_commShift :
    NatTrans.CommShift (whiskerLeft (InjectiveObject.ι C).mapHomotopyCategoryPlus
      F.rightDerivedFunctorPlusUnith) ℤ := by
  have : NatTrans.CommShift (rightDerivedFunctorPlusOnInjectivesUnit F) ℤ :=
    inferInstanceAs (NatTrans.CommShift (rightDerivedFunctorPlusOnInjectivesIso F).inv ℤ)
  have h : (rightDerivedFunctorPlusOnInjectivesUnit F) ≫ (Functor.associator _ _ _).hom =
      whiskerLeft (InjectiveObject.ι C).mapHomotopyCategoryPlus
        F.rightDerivedFunctorPlusUnith := by
    simp [rightDerivedFunctorPlusOnInjectivesUnit]
  rw [← h]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 右导出函子的单位自然变换在整个范畴上均与相干平移交换，
其中也包括并非逐项内射的复形。 -/
instance rightDerivedFunctorPlusUnitCommShift :
    NatTrans.CommShift F.rightDerivedFunctorPlusUnith ℤ where
  shift_comm a := by
    apply _root_.OAI.Algebra.Homology.DerivedFunctorPlusShift.HomotopyCategory.Plus.natTrans_ext_on_injectives C
    · intro K L f hf
      have : IsIso (DerivedCategory.Plus.Qh.map f) :=
        Localization.inverts DerivedCategory.Plus.Qh
          (HomotopyCategory.Plus.quasiIso C) f hf
      change IsIso ((shiftFunctor (DerivedCategory.Plus D) a).map
        (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map f)))
      infer_instance
    · intro K
      let incl := (InjectiveObject.ι C).mapHomotopyCategoryPlus
      have h := NatTrans.shift_app_comm
        (whiskerLeft incl F.rightDerivedFunctorPlusUnith) a K
      simp only [Functor.commShiftIso_comp_hom_app, whiskerLeft_app, Category.assoc] at h
      rw [← F.rightDerivedFunctorPlusUnith.naturality_assoc] at h
      apply (cancel_epi ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map
        ((incl.commShiftIso a).hom.app K))).1
      simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
        Functor.commShiftIso_comp_hom_app, Category.assoc] using h

end Functor
end CategoryTheory

end

end OAI.Algebra.Homology.DerivedFunctorPlusShift

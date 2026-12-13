/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

namespace OAI.Algebra.Homology.DerivedFunctorPlusNaturality

open _root_.CategoryTheory
open _root_.CategoryTheory.NatTrans

/-!
# 有下界的右导出函子之间的自然变换

加性函子之间的自然变换诱导出其右导出函子之间的
自然变换。构造使用了导出函子的泛性质，
并证明了所得变换与导出函子的单位自然变换相容。由此可得
扩大支集和忘掉支集条件的典范映射等。
-/

noncomputable section

open _root_.CategoryTheory

namespace CategoryTheory
open _root_.CategoryTheory
namespace NatTrans
open _root_.CategoryTheory
open _root_.CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- 设 `F,G : C → D` 为阿贝尔范畴之间的加性函子，`α : F → G` 为自然变换。
将 `α` 逐次应用于有下界的上链复形，就得到这里的自然变换，
它作用在有下界的同伦范畴上的诱导函子之间。 -/
def mapHomotopyCategoryPlus (α : F ⟶ G) :
    F.mapHomotopyCategoryPlus ⟶ G.mapHomotopyCategoryPlus where
  app K := ObjectProperty.homMk ((α.mapHomotopyCategory ℤᵘᵖ).app K.obj)
  naturality K L f := by
    ext
    exact (α.mapHomotopyCategory ℤᵘᵖ).naturality f.hom

@[simp]
theorem mapHomotopyCategoryPlus_id (F : C ⥤ D) [F.Additive] :
    _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus (𝟙 F) = 𝟙 F.mapHomotopyCategoryPlus := rfl

@[simp]
theorem mapHomotopyCategoryPlus_comp (α : F ⟶ G) (β : G ⟶ H) :
    _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus (α ≫ β) =
      _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus α ≫ _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus β := rfl

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- 设 `F,G : C → D` 为两个具有导出范畴的阿贝尔范畴之间的加性函子，
并假设 `C` 有足够多的内射对象。自然变换 `α : F → G` 在有下界的导出范畴上
诱导出变换 `RF → RG`。计算时只需将 `α`
逐次应用于内射解消。 -/
def rightDerivedFunctorPlus (α : F ⟶ G) :
    F.rightDerivedFunctorPlus ⟶ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatTrans F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
      (HomotopyCategory.Plus.quasiIso C)
        (Functor.whiskerRight (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus α) DerivedCategory.Plus.Qh)

/-- 在同伦范畴的每个有下界的复形上，与导出函子的单位自然变换相容。 -/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorPlus_unit (α : F ⟶ G) :
    F.rightDerivedFunctorPlusUnith ≫
        Functor.whiskerLeft DerivedCategory.Plus.Qh (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus α) =
      Functor.whiskerRight (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus α) DerivedCategory.Plus.Qh ≫
        G.rightDerivedFunctorPlusUnith :=
  Functor.rightDerivedNatTrans_fac _ _ _ _ _ _

/-- 这一逐点表述说明，在内射解消上计算时，导出变换
由系数变换唯一确定。 -/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorPlus_unit_app (α : F ⟶ G)
    (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusUnith.app K ≫
        (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus α).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus α).app K) ≫
        G.rightDerivedFunctorPlusUnith.app K :=
  Functor.rightDerivedNatTrans_app _ _ _ _ _ _ _

@[simp]
theorem rightDerivedFunctorPlus_id (F : C ⥤ D) [F.Additive] :
    _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus (𝟙 F) = 𝟙 F.rightDerivedFunctorPlus := by
  simp [_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus]

@[simp]
theorem rightDerivedFunctorPlus_comp (α : F ⟶ G) (β : G ⟶ H) :
    _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus (α ≫ β) =
      _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus α ≫ _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus β := by
  simp [_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus]

end NatTrans
end CategoryTheory

namespace CategoryTheory
open _root_.CategoryTheory
namespace NatIso
open _root_.CategoryTheory
open _root_.CategoryTheory.NatIso

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- 设 `F,G : C → D` 为两个具有导出范畴的阿贝尔范畴之间的加性函子，
并假设 `C` 有足够多的内射对象。自然同构 `e : F ≅ G` 诱导出同构 `RF
≅ RG`，它定义在有下界的导出范畴上，由逐次将 `e` 应用于内射解消得到。 -/
def rightDerivedFunctorPlus (e : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus where
  hom := (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus e.hom)
  inv := (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus e.inv)
  hom_inv_id := by
    rw [← _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id,
      _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by
    rw [← _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id,
      _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus_id]

end NatIso
end CategoryTheory

end

end OAI.Algebra.Homology.DerivedFunctorPlusNaturality

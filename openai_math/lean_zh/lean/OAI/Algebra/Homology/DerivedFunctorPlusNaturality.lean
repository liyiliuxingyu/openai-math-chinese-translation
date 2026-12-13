/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
This file has been modified.
-/
import OAI.Algebra.Homology.Notation
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 下有界导出函子的自然性 -/

namespace OAI.Algebra.Homology.DerivedFunctorPlusNaturality

noncomputable section

open _root_.CategoryTheory
open _root_.CategoryTheory.NatTrans

/-!
# 下有界右导出函子之间的自然变换

加性函子之间的自然变换诱导其右导出函子
之间的变换。该构造使用导出的泛性质，
并证明了所得变换与导出单位态射相容。例如，由此可得到
扩大支撑和遗忘支撑的典范映射。
-/

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- 设 `F,G: C → D` 是阿贝尔范畴之间的加性函子，`α: F → G` 为自然
变换。在下有界上链复形的每个次数上应用 `α`，便得到
下有界同伦范畴上的相应诱导函子之间的变换。 -/
def mapHomotopyCategoryPlus (α : F ⟶ G) :
    F.mapHomotopyCategoryPlus ⟶ G.mapHomotopyCategoryPlus where
  app K := ObjectProperty.homMk ((α.mapHomotopyCategory ℤᵘᵖ).app K.obj)
  naturality K L f := by
    ext
    exact (α.mapHomotopyCategory ℤᵘᵖ).naturality f.hom

@[simp]
theorem mapHomotopyCategoryPlus_id (F : C ⥤ D) [F.Additive] :
    NatTrans.mapHomotopyCategoryPlus (𝟙 F) = 𝟙 F.mapHomotopyCategoryPlus := rfl

@[simp]
theorem mapHomotopyCategoryPlus_comp (α : F ⟶ G) (β : G ⟶ H) :
    NatTrans.mapHomotopyCategoryPlus (α ≫ β) =
      NatTrans.mapHomotopyCategoryPlus α ≫ NatTrans.mapHomotopyCategoryPlus β := rfl

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- 设 `F,G: C → D` 为两个具有导出范畴的阿贝尔范畴之间的加性函子，
并假设 `C` 有足够多的内射对象。自然变换 `α: F → G` 在
下有界导出范畴上诱导变换 `RF → RG`。可通过将 `α`
逐次应用于内射解消来计算该变换。 -/
def rightDerivedFunctorPlus (α : F ⟶ G) :
    F.rightDerivedFunctorPlus ⟶ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatTrans F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
      (HomotopyCategory.Plus.quasiIso C)
        (Functor.whiskerRight (NatTrans.mapHomotopyCategoryPlus α) DerivedCategory.Plus.Qh)

/-- 在每个下有界同伦复形上与导出单位态射的相容性。 -/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorPlus_unit (α : F ⟶ G) :
    F.rightDerivedFunctorPlusUnith ≫
        Functor.whiskerLeft DerivedCategory.Plus.Qh (NatTrans.rightDerivedFunctorPlus α) =
      Functor.whiskerRight (NatTrans.mapHomotopyCategoryPlus α) DerivedCategory.Plus.Qh ≫
        G.rightDerivedFunctorPlusUnith :=
  Functor.rightDerivedNatTrans_fac _ _ _ _ _ _

/-- 当使用内射解消计算时，逐点形式表明导出变换由系数变换
唯一确定。 -/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorPlus_unit_app (α : F ⟶ G)
    (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusUnith.app K ≫
        (NatTrans.rightDerivedFunctorPlus α).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((NatTrans.mapHomotopyCategoryPlus α).app K) ≫
        G.rightDerivedFunctorPlusUnith.app K :=
  Functor.rightDerivedNatTrans_app _ _ _ _ _ _ _

@[simp]
theorem rightDerivedFunctorPlus_id (F : C ⥤ D) [F.Additive] :
    NatTrans.rightDerivedFunctorPlus (𝟙 F) = 𝟙 F.rightDerivedFunctorPlus := by
  simp [NatTrans.rightDerivedFunctorPlus]

@[simp]
theorem rightDerivedFunctorPlus_comp (α : F ⟶ G) (β : G ⟶ H) :
    NatTrans.rightDerivedFunctorPlus (α ≫ β) =
      NatTrans.rightDerivedFunctorPlus α ≫ NatTrans.rightDerivedFunctorPlus β := by
  simp [NatTrans.rightDerivedFunctorPlus]

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso
open _root_.CategoryTheory.NatIso

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- 设 `F,G: C → D` 为两个具有导出范畴的阿贝尔范畴之间的加性函子，
并假设 `C` 有足够多的内射对象。自然同构 `e: F ≅ G` 诱导同构 `RF
≅ RG`，它定义在下有界导出范畴上，由将 `e` 逐次应用于内射解消而得。 -/
def rightDerivedFunctorPlus (e : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus where
  hom := (NatTrans.rightDerivedFunctorPlus e.hom)
  inv := (NatTrans.rightDerivedFunctorPlus e.inv)
  hom_inv_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id,
      NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id,
      NatTrans.rightDerivedFunctorPlus_id]

end CategoryTheory.NatIso

end

end OAI.Algebra.Homology.DerivedFunctorPlusNaturality

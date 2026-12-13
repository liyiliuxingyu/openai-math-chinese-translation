/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSectionsShift
import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusShiftNaturality

namespace OAI.AlgebraicTopology.Support.DerivedSectionsNaturality

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 带闭支撑的导出截面的自然性

扩大支撑的映射来自核的包含映射，再借助泛性质
导出。特别地，忘却支撑就是将支撑扩大到整个空间的映射。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u})

/-- 忘却支撑的包含映射就是核的单态射。 -/
instance sheafSectionsSupportedOutsideInclusion_mono (U : Opens X)
    (F : Sheaf AddCommGrpCat.{u} X) :
    Mono ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F) :=
  inferInstanceAs (Mono (kernel.ι ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F)))

/-- 限制到 `U` 再推前时所用的环境开集。 -/
abbrev openRestrictionImage (U W : Opens X) : Opens X :=
  U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map U.inclusion').obj W)

theorem openRestrictionImage_mono {U V : Opens X} (h : V ≤ U) (W : Opens X) :
    openRestrictionImage X V W ≤ openRestrictionImage X U W := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨⟨y.1, h y.2⟩, hy, rfl⟩

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集。从限制到 `U` 后的直像
到限制到 `V` 后的直像的自然映射，在层 `F` 和开集 `W` 处由
`F(W ∩ U) → F(W ∩ V)` 给出。 -/
def openRestrictionPushforwardMap {U V : Opens X} (h : V ≤ U) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U ⟶ _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X V where
  app F := ⟨{
    app W := F.obj.map (homOfLE (openRestrictionImage_mono X h W.unop)).op
    naturality W W' f := by
      change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
      rw [← F.obj.map_comp, ← F.obj.map_comp]
      congr 1 }⟩
  naturality F G f := by
    apply CategoryTheory.Sheaf.hom_ext_iff.mpr
    ext W : 2
    exact (f.hom.naturality _).symm

/-- 进一步限制与从环境层直接限制所得的映射相同。 -/
@[reassoc (attr := simp)]
theorem toOpenRestrictionPushforward_comp {U V : Opens X} (h : V ≤ U) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U ≫ openRestrictionPushforwardMap X h =
      _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X V := by
  ext F : 2
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  ext W : 2
  change F.obj.map _ ≫ F.obj.map _ = F.obj.map _
  rw [← F.obj.map_comp]
  congr 1

/-- 从支撑在 `U` 外的截面到支撑在较小的开集
`V` 外的截面的典范包含映射。 -/
def sheafSectionsSupportedOutsideMap {U V : Opens X} (h : V ≤ U) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U ⟶ _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V where
  app F := _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.liftSheafSectionsSupportedOutside X V
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F) (by
      rw [← NatTrans.congr_app (toOpenRestrictionPushforward_comp X h) F]
      simp only [NatTrans.comp_app, ← Category.assoc,
        _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion_restriction, zero_comp])
  naturality F G f := by
    apply (cancel_mono ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app G)).1
    simp only [Category.assoc, _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.liftSheafSectionsSupportedOutside_inclusion]
    rw [(_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).naturality f,
      ← Category.assoc, _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.liftSheafSectionsSupportedOutside_inclusion]
    exact (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).naturality f

/-- 扩大支撑保持到系数层的包含映射。 -/
@[reassoc (attr := simp)]
theorem sheafSectionsSupportedOutsideMap_inclusion {U V : Opens X} (h : V ≤ U) :
    sheafSectionsSupportedOutsideMap X h ≫ _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V =
      _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U := by
  ext F
  exact _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.liftSheafSectionsSupportedOutside_inclusion X V _ _

@[simp]
theorem sheafSectionsSupportedOutsideMap_refl (U : Opens X) :
    sheafSectionsSupportedOutsideMap X (le_refl U) = 𝟙 (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U) := by
  ext F
  apply (cancel_mono ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F)).1
  simp [sheafSectionsSupportedOutsideMap]

@[reassoc (attr := simp)]
theorem sheafSectionsSupportedOutsideMap_comp {U V W : Opens X}
    (h : V ≤ U) (h' : W ≤ V) :
    sheafSectionsSupportedOutsideMap X h ≫ sheafSectionsSupportedOutsideMap X h' =
      sheafSectionsSupportedOutsideMap X (h'.trans h) := by
  ext F
  apply (cancel_mono ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X W).app F)).1
  simp [sheafSectionsSupportedOutsideMap]

/-- 闭子集在系数层层面上的支撑扩大映射。 -/
def sheafSectionsWithClosedSupportMap {Z W : Closeds X} (h : Z ≤ W) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsWithClosedSupport X Z ⟶ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsWithClosedSupport X W :=
  sheafSectionsSupportedOutsideMap X (show W.compl ≤ Z.compl from fun _ hx hz ↦ hx (h hz))

/-- 设 `Z ⊆ W` 为拓扑空间 `X` 的闭子集。对于阿贝尔群层，此自然变换
将支撑于 `Z` 的整体截面群嵌入
支撑于 `W` 的整体截面群。 -/
def closedSupportSectionsMap {Z W : Closeds X} (h : Z ≤ W) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.closedSupportSections X Z ⟶ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.closedSupportSections X W :=
  Functor.whiskerRight (sheafSectionsWithClosedSupportMap X h)
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat ⋙
      (evaluation _ AddCommGrpCat).obj (op ⊤))

@[simp]
theorem closedSupportSectionsMap_refl (Z : Closeds X) :
    closedSupportSectionsMap X (le_refl Z) = 𝟙 (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.closedSupportSections X Z) := by
  simp [closedSupportSectionsMap, sheafSectionsWithClosedSupportMap]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem closedSupportSectionsMap_comp {Z W T : Closeds X} (h : Z ≤ W) (h' : W ≤ T) :
    closedSupportSectionsMap X h ≫ closedSupportSectionsMap X h' =
      closedSupportSectionsMap X (h.trans h') := by
  simp [closedSupportSectionsMap, sheafSectionsWithClosedSupportMap,
    ← Functor.whiskerRight_comp]

local instance derivedSupportNaturalitySheafDerivedCategory :
    HasDerivedCategory (Sheaf AddCommGrpCat.{u} X) := HasDerivedCategory.standard _

local instance derivedSupportNaturalityGroupDerivedCategory :
    HasDerivedCategory AddCommGrpCat.{u} := HasDerivedCategory.standard _

/-- 设 `Z ⊆ W` 为拓扑空间 `X` 的闭子集。下有界层复形上的此自然映射 `RΓ_Z(X,-) →
RΓ_W(X,-)` 是对内射解消应用带支撑整体截面之间
的包含映射得到的。 -/
def derivedClosedSupportSectionsMap {Z W : Closeds X} (h : Z ≤ W) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSections X Z ⟶ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSections X W :=
  (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus (closedSupportSectionsMap X h))

/-- 支撑扩大映射与相容的平移可交换。 -/
instance derivedClosedSupportSectionsMap_commShift {Z W : Closeds X} (h : Z ≤ W) :
    NatTrans.CommShift (derivedClosedSupportSectionsMap X h) ℤ :=
  inferInstanceAs (NatTrans.CommShift (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus (closedSupportSectionsMap X h)) ℤ)

@[simp]
theorem derivedClosedSupportSectionsMap_refl (Z : Closeds X) :
    derivedClosedSupportSectionsMap X (le_refl Z) =
      𝟙 (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSections X Z) := by
  simp [derivedClosedSupportSectionsMap, _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSections]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem derivedClosedSupportSectionsMap_comp {Z W T : Closeds X}
    (h : Z ≤ W) (h' : W ≤ T) :
    derivedClosedSupportSectionsMap X h ≫ derivedClosedSupportSectionsMap X h' =
      derivedClosedSupportSectionsMap X (h.trans h') := by
  simp [derivedClosedSupportSectionsMap, ← _root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus_comp]

/-- 导出单位所成的交换方块确定了内射解消上的支撑映射。 -/
@[reassoc (attr := simp)]
theorem derivedClosedSupportSectionsMap_unit_app {Z W : Closeds X} (h : Z ≤ W)
    (K : HomotopyCategory.Plus (Sheaf AddCommGrpCat.{u} X)) :
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSectionsUnit X Z).app K ≫
        (derivedClosedSupportSectionsMap X h).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          ((_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.mapHomotopyCategoryPlus (closedSupportSectionsMap X h)).app K) ≫
        (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSectionsUnit X W).app K :=
  (_root_.OAI.Algebra.Homology.DerivedFunctorPlusNaturality.CategoryTheory.NatTrans.rightDerivedFunctorPlus_unit_app (closedSupportSectionsMap X h)) K

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.DerivedSectionsNaturality

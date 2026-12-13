/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.AlgebraicTopology.Support.DerivedSections
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sets.Closeds

namespace OAI.AlgebraicTopology.Support.DerivedSectionsOn

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 带支撑的层截面的具体构造及其右导出函子

关于下述模块中各项定义的引理
`HodgeConjecture.Definitions.AlgebraicTopology.Support.DerivedSections`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite
universe u
namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf
variable (X : TopCat.{u})

@[reassoc (attr := simp)]
lemma sheafSectionsSupportedOutsideInclusion_restriction (U : Opens X)
    (F : Sheaf AddCommGrpCat.{u} X) :
    (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F ≫
      (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F = 0 :=
  kernel.condition _

end Sheaf
end TopCat
end

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u})

/-- 设 `U` 为拓扑空间 `X` 中的开集，`f : F → G` 为限制到 `U` 后为零的
阿贝尔群层态射。这里给出 `f` 经由 `G` 的一个子层的唯一分解，
该子层由支撑于 `X \ U` 的截面组成。 -/
def liftSheafSectionsSupportedOutside (U : Opens X)
    {F G : Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    (hf : f ≫ (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app G = 0) :
    F ⟶ (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj G :=
  kernel.lift _ f hf

@[reassoc (attr := simp)]
lemma liftSheafSectionsSupportedOutside_inclusion (U : Opens X)
    {F G : Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    (hf : f ≫ (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app G = 0) :
    liftSheafSectionsSupportedOutside X U f hf ≫
      (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app G = f :=
  kernel.lift_ι _ _ _

/-- 设 `X` 为拓扑空间，`U,V ⊆ X` 为开集，`F` 为阿贝尔群层。这里将
支撑于 `X \ U` 的子层在 `V` 上的截面与 `ker(F(V) → F(V ∩ U))` 等同，
其中的映射为限制映射。 -/
def sheafSectionsSupportedOutsideOnOpenIso (U V : Opens X)
    (F : Sheaf AddCommGrpCat.{u} X) :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj F).presheaf.obj (op V) ≅
      kernel (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app (op V)) :=
  let ev : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
    sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat ⋙
      (evaluation _ AddCommGrpCat).obj (op V)
  letI : ev.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : PreservesLimitsOfShape WalkingParallelPair ev :=
    comp_preservesLimitsOfShape
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V))
  PreservesKernel.iso ev ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F)

/-- 核之间的比较保持带支撑截面到
全体截面的包含映射。 -/
@[reassoc (attr := simp)]
lemma sheafSectionsSupportedOutsideOnOpenIso_hom_ι (U V : Opens X)
    (F : Sheaf AddCommGrpCat.{u} X) :
    (sheafSectionsSupportedOutsideOnOpenIso X U V F).hom ≫
      kernel.ι (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app (op V)) =
        ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F).hom.app (op V) := by
  let ev : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
    sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat ⋙
      (evaluation _ AddCommGrpCat).obj (op V)
  let _ : ev.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let _ : PreservesLimitsOfShape WalkingParallelPair ev :=
    comp_preservesLimitsOfShape
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V))
  change (PreservesKernel.iso ev ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F)).hom ≫
    _ = _
  exact kernelComparison_comp_ι ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F) ev

/-- 设 `X` 为拓扑空间，`Z ⊆ X` 为闭集。此函子将阿贝尔群层
`F` 送至子层 `Γ_Z(F)`。该子层在 `V` 上的截面是 `F(V)` 中在
`V \ Z` 上为零的元素。它是到从 `X \ Z` 取得的直像的限制态射的核。 -/
def sheafSectionsWithClosedSupport (Z : Closeds X) :
    Sheaf AddCommGrpCat.{u} X ⥤ Sheaf AddCommGrpCat.{u} X :=
  _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X Z.compl

instance (Z : Closeds X) : (sheafSectionsWithClosedSupport X Z).Additive :=
  inferInstanceAs (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X Z.compl).Additive

/-- 设 `X` 为拓扑空间，`Z ⊆ X` 为闭集。此函子将阿贝尔群层
`F` 送至 `Γ_Z(X,F) = ker(F(X) → F(X \ Z))`，即支撑
包含于 `Z` 的整体截面所成的群。 -/
def closedSupportSections (Z : Closeds X) :
    Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  sheafSectionsWithClosedSupport X Z ⋙
    sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat ⋙
    (evaluation _ AddCommGrpCat).obj (op ⊤)

instance (Z : Closeds X) : (closedSupportSections X Z).Additive where
  map_add {F G} f g :=
    congrArg (fun h : (sheafSectionsWithClosedSupport X Z).obj F ⟶
        (sheafSectionsWithClosedSupport X Z).obj G => h.hom.app (op ⊤))
      ((sheafSectionsWithClosedSupport X Z).map_add (f := f) (g := g))

attribute [local instance] _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.supportSheafHasDerivedCategory

attribute [local instance] _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.supportGroupsHasDerivedCategory

/-- 设 `X` 为拓扑空间，`Z ⊆ X` 为闭集。阿贝尔群层的下有界复形上
的此右导出函子先用内射解消替换给定复形，再
在每个次数上取由在 `Z` 外为零的截面构成的子层。其取值
是 `X` 上层的下有界导出范畴中的复形。 -/
def derivedSheafSectionsWithClosedSupport (Z : Closeds X) :
    DerivedCategory.Plus (Sheaf AddCommGrpCat.{u} X) ⥤
      DerivedCategory.Plus (Sheaf AddCommGrpCat.{u} X) :=
  (sheafSectionsWithClosedSupport X Z).rightDerivedFunctorPlus

/-- 设 `X` 为拓扑空间，`Z ⊆ X` 为闭集。给定阿贝尔群层的下有界
复形 `K`，分解映射 `K → I` 逐项诱导由支撑于 `Z` 的截面
构成的子层到 `I` 的相应子层的映射。这里给出由此得到的
与层值右导出函子的自然比较。 -/
def derivedSheafSectionsWithClosedSupportUnit (Z : Closeds X) :
    (sheafSectionsWithClosedSupport X Z).mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ derivedSheafSectionsWithClosedSupport X Z :=
  (sheafSectionsWithClosedSupport X Z).rightDerivedFunctorPlusUnith

/-- 此构造满足 Mathlib 中右导出函子的泛性质。 -/
instance derivedSheafSectionsWithClosedSupport_isRightDerivedFunctor (Z : Closeds X) :
    (derivedSheafSectionsWithClosedSupport X Z).IsRightDerivedFunctor
      (derivedSheafSectionsWithClosedSupportUnit X Z)
      (HomotopyCategory.Plus.quasiIso (Sheaf AddCommGrpCat.{u} X)) := by
  dsimp only [derivedSheafSectionsWithClosedSupport,
    derivedSheafSectionsWithClosedSupportUnit]
  infer_instance

/-- 设 `X` 为拓扑空间，`Z ⊆ X` 为闭集。从下有界层复形到
阿贝尔群的下有界导出范畴的函子 `RΓ_Z(X,-)` 可用内射解消
`I` 计算。在 `q` 次，取 `I^q` 在 `X \ Z` 上为零的整体截面。所得复形的
`n` 次上同调就是支撑于 `Z` 的上同调。 -/
def derivedClosedSupportSections (Z : Closeds X) :
    DerivedCategory.Plus (Sheaf AddCommGrpCat.{u} X) ⥤
      DerivedCategory.Plus AddCommGrpCat.{u} :=
  (closedSupportSections X Z).rightDerivedFunctorPlus

/-- 设 `X` 为拓扑空间，`Z ⊆ X` 为闭集。给定阿贝尔群层的下有界
复形 `K`，此自然映射将 `K` 中支撑于 `Z` 的整体截面复形
与其右导出值 `RΓ_Z(X,K)` 作比较。它由从 `K` 到其一个内射解消
的映射诱导。 -/
def derivedClosedSupportSectionsUnit (Z : Closeds X) :
    (closedSupportSections X Z).mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ derivedClosedSupportSections X Z :=
  (closedSupportSections X Z).rightDerivedFunctorPlusUnith

/-- 群值带支撑截面的导出构造满足相应右导出函子
的泛性质。 -/
instance derivedClosedSupportSections_isRightDerivedFunctor (Z : Closeds X) :
    (derivedClosedSupportSections X Z).IsRightDerivedFunctor
      (derivedClosedSupportSectionsUnit X Z)
      (HomotopyCategory.Plus.quasiIso (Sheaf AddCommGrpCat.{u} X)) := by
  dsimp only [derivedClosedSupportSections, derivedClosedSupportSectionsUnit]
  infer_instance

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.DerivedSectionsOn

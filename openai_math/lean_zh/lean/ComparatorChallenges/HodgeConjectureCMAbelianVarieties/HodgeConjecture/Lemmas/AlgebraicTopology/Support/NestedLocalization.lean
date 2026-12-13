/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSectionsNaturality
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSectionsLocalization
import HodgeConjecture.Mathlib.CategoryTheory.Abelian.KernelCompositionShortExact
import Mathlib.Algebra.Homology.HomologySequence

namespace OAI.AlgebraicTopology.Support.NestedLocalization

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 两个嵌套闭支撑之间的局部化

设 `V ⊆ U` 为开集。对于内射系数层，限制态射 `F → j_{U*}F|U → j_{V*}F|V`
给出短正合列
`0 → Γ_{X∖U} F → Γ_{X∖V} F → ker(j_{U*}F|U → j_{V*}F|V) → 0`。
最后一个非零项具体就是由 `U` 上在 `V` 上为零的截面构成的层，
这里将它视为 `X` 上的层。因此，对闭支撑 `S ⊆ Z`，取
`U = X∖S` 和 `V = X∖Z`，该序列就对应于从 `Z` 中去掉 `S`。

由于对内射系数层（事实上只需是松层）第一个限制映射是满射，
正合性在每个开集上都得以保持。由此得到的典范映射纤维比较，
就是跨越奇异层片作延拓所需的代数局部化步骤。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u}) {U V : Opens X} (h : V ≤ U)

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集，`F` 为阿贝尔群层。
此函子将 `F` 送至 `j_{U*}(F|_U) → j_{V*}(F|_V)` 的核。该核在开集 `W` 上的截面
是 `F(W ∩ U)` 中在 `W ∩ V` 上为零的元素。 -/
def sheafSectionsBetweenOpens : Sheaf AddCommGrpCat.{u} X ⥤ Sheaf AddCommGrpCat.{u} X where
  obj F := kernel ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F)
  map f := kernel.map _ _ ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U).map f)
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X V).map f)
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).naturality f).symm
  map_id F := by
    apply (cancel_mono (kernel.ι _)).1
    simp
  map_comp f g := by
    apply (cancel_mono (kernel.ι _)).1
    simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
instance : (sheafSectionsBetweenOpens X h).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).1
    simp [sheafSectionsBetweenOpens, Preadditive.add_comp, Preadditive.comp_add]

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集，`F` 为阿贝尔群层。
对于开集 `W`，这里将从 `U` 到 `V` 的限制态射的核层在 `W` 上
的截面与 `F(W ∩ U) → F(W ∩ V)` 的核等同。 -/
def sheafSectionsBetweenOpensOnOpenIso (W : Opens X) (F : Sheaf AddCommGrpCat.{u} X) :
    ((sheafSectionsBetweenOpens X h).obj F).obj.obj (op W) ≅
      kernel (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F).hom.app (op W)) :=
  PreservesKernel.iso (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W) ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F)

@[reassoc (attr := simp)]
lemma sheafSectionsBetweenOpensOnOpenIso_hom_ι (W : Opens X)
    (F : Sheaf AddCommGrpCat.{u} X) :
    (sheafSectionsBetweenOpensOnOpenIso X h W F).hom ≫
        kernel.ι (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F).hom.app (op W)) =
      (kernel.ι ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F)).hom.app (op W) :=
  kernelComparison_comp_ι ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F) (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W)

/-- 将环境空间中在 `V` 上为零的截面限制到 `U`。 -/
def toSheafSectionsBetweenOpens :
    _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V ⟶ sheafSectionsBetweenOpens X h where
  app F := kernel.map ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X V).app F)
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F)
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F) (𝟙 _)
    (by simpa only [Category.comp_id, NatTrans.comp_app] using
      (NatTrans.congr_app (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.toOpenRestrictionPushforward_comp X h) F).symm)
  naturality F G f := by
    apply (cancel_mono (kernel.ι ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app G))).1
    simp only [_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside, sheafSectionsBetweenOpens, kernel.map,
      kernel.lift_ι, Category.assoc, kernel.lift_ι_assoc]
    exact congrArg
      (fun q => kernel.ι ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X V).app F) ≫ q)
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).naturality f)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 将支撑在 `U` 外的截面限制到 `U`，所得截面为零。 -/
@[reassoc (attr := simp)]
lemma sheafSectionsSupportedOutsideMap_toBetween :
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.sheafSectionsSupportedOutsideMap X h ≫ toSheafSectionsBetweenOpens X h = 0 := by
  ext F : 2
  apply (cancel_mono (kernel.ι _)).1
  simp [toSheafSectionsBetweenOpens, _root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.sheafSectionsSupportedOutsideMap,
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.liftSheafSectionsSupportedOutside, _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion]

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集，`F` 为阿贝尔群层。
这里给出序列 `Γ_{X \ U}(F) → Γ_{X \ V}(F) → ker(j_{U*}(F|_U) → j_{V*}(F|_V))`。
第一个映射扩大支撑，第二个映射将截面限制到 `U`。 -/
def nestedSupportRestrictionShortComplex (F : Sheaf AddCommGrpCat.{u} X) :
    ShortComplex (Sheaf AddCommGrpCat.{u} X) :=
  ShortComplex.mk ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.sheafSectionsSupportedOutsideMap X h).app F)
    ((toSheafSectionsBetweenOpens X h).app F)
    (NatTrans.congr_app (sheafSectionsSupportedOutsideMap_toBetween X h) F)

/-- 支撑序列恰为三个核构成的典范序列。 -/
lemma nestedSupportRestrictionShortComplex_eq (F : Sheaf AddCommGrpCat.{u} X) :
    nestedSupportRestrictionShortComplex X h F =
      _root_.OAI.CategoryTheory.Abelian.KernelCompositionShortExact.kernelFactorizationShortComplex
        ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F)
        ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F)
        ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X V).app F)
        (NatTrans.congr_app (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.toOpenRestrictionPushforward_comp X h) F) := rfl

/-- 利用各项均为松层，得到求值后的正合性。 -/
lemma nestedSupportRestrictionSectionsShortComplex_shortExact (W : Opens X)
    (F : Sheaf AddCommGrpCat.{u} X) [Injective F] :
    ((nestedSupportRestrictionShortComplex X h F).map (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W)).ShortExact := by
  rw [nestedSupportRestrictionShortComplex_eq]
  have : Epi ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W).map ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F)) :=
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.toOpenRestrictionPushforward_app_epi X U F W
  exact _root_.OAI.CategoryTheory.Abelian.KernelCompositionShortExact.kernelFactorizationShortComplex_map_shortExact _ _ _ _ _

/-- 层复形上逐项对系数层构造的嵌套支撑序列。 -/
def nestedSupportRestrictionComplexShortComplex
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) :
    ShortComplex (CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) :=
  ShortComplex.mk
    (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.sheafSectionsSupportedOutsideMap X h).mapHomologicalComplex ℤᵘᵖ).app K)
    (((toSheafSectionsBetweenOpens X h).mapHomologicalComplex ℤᵘᵖ).app K)
    (by ext n; exact NatTrans.congr_app (sheafSectionsSupportedOutsideMap_toBetween X h) (K.X n))

/-- 设 `V ⊆ U` 及 `W` 均为拓扑空间 `X` 的开子集，`K` 为
以整数为指标的阿贝尔群层复形。这里给出复形的序列，
它逐次由支撑的包含映射和限制映射构成，可写为
`Γ_{X \ U}(W,K) → Γ_{X \ V}(W,K) → ker(K(W ∩ U) → K(W ∩ V))`。 -/
def nestedSupportRestrictionSectionsComplexShortComplex (W : Opens X)
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ) :=
  (nestedSupportRestrictionComplexShortComplex X h K).map
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W).mapHomologicalComplex ℤᵘᵖ)

lemma nestedSupportRestrictionSectionsComplexShortComplex_shortExact (W : Opens X)
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) [∀ n, Injective (K.X n)] :
    (nestedSupportRestrictionSectionsComplexShortComplex X h W K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    fun n => nestedSupportRestrictionSectionsShortComplex_shortExact X h W (K.X n)

/-- 若较小支撑所对应的两个相邻上同调群消失，则去掉该支撑保持 `n` 次上同调不变。
这两项消失性都是延拓引理的假设。 -/
lemma nestedSupportRestriction_homologyMap_isIso_of_vanishing (W : Opens X)
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) [∀ n, Injective (K.X n)]
    (n : ℤ)
    (hn : IsZero ((nestedSupportRestrictionSectionsComplexShortComplex X h W K).X₁.homology n))
    (hn₁ : IsZero
      ((nestedSupportRestrictionSectionsComplexShortComplex X h W K).X₁.homology (n + 1))) :
    IsIso (HomologicalComplex.homologyMap
      (nestedSupportRestrictionSectionsComplexShortComplex X h W K).g n) := by
  let S := nestedSupportRestrictionSectionsComplexShortComplex X h W K
  have hS := nestedSupportRestrictionSectionsComplexShortComplex_shortExact X h W K
  have : Mono (HomologicalComplex.homologyMap S.g n) :=
    (hS.homology_exact₂ n).mono_g (hn.eq_zero_of_src _)
  have : Epi (HomologicalComplex.homologyMap S.g n) :=
    (hS.homology_exact₃ n (n + 1) (by simp)).epi_f (hn₁.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.NestedLocalization

/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.NestedLocalization
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.FlasqueSections
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.SectionRestrictionCone

namespace OAI.AlgebraicTopology.Support.NestedOnOpen

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 局部化序列末项的开集模型

若 `V ≤ U`，则由 `U` 上在 `V` 上为零的截面构成的层的整体截面，与
环境空间上由在 `V` 上为零的截面构成的层在 `U` 上的截面典范同构，
二者均为限制映射 `F(U) → F(V)` 的核。这一比较关于
系数层具有函子性，因而将嵌套支撑局部化中的最后一个复形与
较小闭支撑的补集上的带支撑截面复形等同。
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

theorem openRestrictionImage_top (U : Opens X) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionImage X U ⊤ = U := by simp

theorem openRestrictionImage_eq_of_le {U V : Opens X} (h : V ≤ U) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionImage X V U = V := by simp_all

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开集，`j` 为包含映射。对于每个阿贝尔群层 `F`，
此自然同构将 `Γ(X, j_*(F|_U))` 与 `F(U)` 等同。 -/
def openRestrictionPushforwardTopEvaluationIso (U : Opens X) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U ⋙ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X ⊤ ≅ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U :=
  NatIso.ofComponents (fun F =>
    F.obj.mapIso (eqToIso (congrArg op (openRestrictionImage_top X U))))
    (fun f => (f.hom.naturality _).symm)

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集，`F` 为阿贝尔群层。
这里将 `j_{U*}(F|_U) → j_{V*}(F|_V)` 的核层嵌入 `j_{U*}(F|_U)`。在
开集 `W` 上，它将 `W ∩ U` 上在 `W ∩ V` 上为零的截面纳入 `W ∩
U` 上的全体截面。 -/
def sheafSectionsBetweenOpensInclusion {U V : Opens X} (h : V ≤ U) :
    _root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.sheafSectionsBetweenOpens X h ⟶ _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U where
  app F := kernel.ι ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F)
  naturality F G f := by simp [_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.sheafSectionsBetweenOpens]

variable {U V : Opens X} (h : V ≤ U)

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集，`F` 为阿贝尔群层。
这里将 `j_{V*}(F|_V)` 的整体截面与其在 `U` 上的截面等同。
由于 `V ⊆ U`，这两个群均为 `F(V)`。 -/
def nestedSupportRestrictionTargetIso (F : Sheaf AddCommGrpCat.{u} X) :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X V).obj F).obj.obj (op ⊤) ≅
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X V).obj F).obj.obj (op U) :=
  F.obj.mapIso (eqToIso (congrArg op
    ((openRestrictionImage_top X V).trans (openRestrictionImage_eq_of_le X h).symm)))

/-- 两个限制箭头之间的比较就是预层的限制交换方块。 -/
@[reassoc]
theorem nestedSupportRestrictionTargetIso_square (F : Sheaf AddCommGrpCat.{u} X) :
    (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionPushforwardMap X h).app F).hom.app (op ⊤)) ≫
        (nestedSupportRestrictionTargetIso X h F).hom =
      (openRestrictionPushforwardTopEvaluationIso X U).hom.app F ≫
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X V).app F).hom.app (op U)) := by
  change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
  rw [← F.obj.map_comp, ← F.obj.map_comp]
  congr 1

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集，`F` 为阿贝尔群层。
这里将 `ker(j_{U*}(F|_U) → j_{V*}(F|_V))` 的整体截面与
`F` 中支撑于 `X \ V` 的子层在 `U` 上的截面等同。二者均为 `F(U) → F(V)` 的核。 -/
def sheafSectionsBetweenOpensGlobalIso (F : Sheaf AddCommGrpCat.{u} X) :
    ((_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.sheafSectionsBetweenOpens X h).obj F).obj.obj (op ⊤) ≅
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).obj F).obj.obj (op U) :=
  _root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.sheafSectionsBetweenOpensOnOpenIso X h ⊤ F ≪≫
    kernel.mapIso _ _ ((openRestrictionPushforwardTopEvaluationIso X U).app F)
      (nestedSupportRestrictionTargetIso X h F)
      (nestedSupportRestrictionTargetIso_square X h F) ≪≫
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso X V U F).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 此比较保持到 `U` 上的截面群的包含映射。 -/
@[reassoc (attr := simp)]
theorem sheafSectionsBetweenOpensGlobalIso_hom_inclusion
    (F : Sheaf AddCommGrpCat.{u} X) :
    (sheafSectionsBetweenOpensGlobalIso X h F).hom ≫
        ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app F).hom.app (op U) =
      ((sheafSectionsBetweenOpensInclusion X h).app F).hom.app (op ⊤) ≫
        (openRestrictionPushforwardTopEvaluationIso X U).hom.app F := by
  rw [← _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso_hom_ι X V U F]
  simp only [sheafSectionsBetweenOpensGlobalIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, kernel.mapIso_hom, kernel.map,
    kernel.lift_ι]
  rw [_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.sheafSectionsBetweenOpensOnOpenIso_hom_ι_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 关于系数层的自然性。 -/
@[reassoc]
theorem sheafSectionsBetweenOpensGlobalIso_naturality
    {F G : Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) :
    (((_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.sheafSectionsBetweenOpens X h).map f).hom.app (op ⊤)) ≫
        (sheafSectionsBetweenOpensGlobalIso X h G).hom =
      (sheafSectionsBetweenOpensGlobalIso X h F).hom ≫
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).map f).hom.app (op U)) := by
  have : Mono (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app G).hom.app (op U)) := by
    rw [← _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso_hom_ι X V U G]
    infer_instance
  apply (cancel_mono (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app G).hom.app (op U))).1
  rw [Category.assoc, sheafSectionsBetweenOpensGlobalIso_hom_inclusion]
  have h₁ := congrArg (fun q => q.hom.app (op ⊤))
    ((sheafSectionsBetweenOpensInclusion X h).naturality f)
  have h₂ := congrArg (fun q => q.hom.app (op U))
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).naturality f)
  change (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).map f).hom.app (op U)) ≫
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app G).hom.app (op U) =
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app F).hom.app (op U) ≫
      f.hom.app (op U) at h₂
  change (((_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.sheafSectionsBetweenOpens X h).map f).hom.app (op ⊤)) ≫
      ((sheafSectionsBetweenOpensInclusion X h).app G).hom.app (op ⊤) =
    ((sheafSectionsBetweenOpensInclusion X h).app F).hom.app (op ⊤) ≫
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U).map f).hom.app (op ⊤)) at h₁
  rw [Category.assoc, h₂, sheafSectionsBetweenOpensGlobalIso_hom_inclusion_assoc]
  rw [← Category.assoc, h₁, Category.assoc]
  exact congrArg (fun q =>
    ((sheafSectionsBetweenOpensInclusion X h).app F).hom.app (op ⊤) ≫ q)
      ((openRestrictionPushforwardTopEvaluationIso X U).hom.naturality f)

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集。对每个阿贝尔群层 `F`，
从 `U` 到 `V` 的限制态射的核层的整体截面就是 `F` 在
`U` 上且在 `V` 上为零的截面。这里将这一等同表示为关于 `F` 的自然同构。 -/
def sheafSectionsBetweenOpensGlobalNatIso :
    _root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.sheafSectionsBetweenOpens X h ⋙ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X ⊤ ≅
      _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V ⋙ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U :=
  NatIso.ofComponents (sheafSectionsBetweenOpensGlobalIso X h)
    (fun f => sheafSectionsBetweenOpensGlobalIso_naturality X h f)

/-- 设 `V ⊆ U` 为拓扑空间 `X` 的开子集，`K` 为以整数为指标的层复形。
这里将支撑 `X \ U ⊆ X \ V` 所对应的整体序列中的最后一个复形与
`K` 在 `U` 上且在 `V` 上为零的截面复形等同。在每个次数上，二者均为 `K^q(U) →
K^q(V)` 的核。 -/
def nestedSupportRestrictionLastComplexIso
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) :
    (_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionSectionsComplexShortComplex X h ⊤ K).X₃ ≅
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).obj
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapHomologicalComplex ℤᵘᵖ).obj K) :=
  (NatIso.mapHomologicalComplex (sheafSectionsBetweenOpensGlobalNatIso X h) ℤᵘᵖ).app K

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 在核之间的比较下，局部化序列的最后一个映射就是
将带支撑截面限制到 `U` 的映射。 -/
@[reassoc]
theorem toSheafSectionsBetweenOpens_global_comparison
    (F : Sheaf AddCommGrpCat.{u} X) :
    ((_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.toSheafSectionsBetweenOpens X h).app F).hom.app (op ⊤) ≫
        (sheafSectionsBetweenOpensGlobalIso X h F).hom =
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).obj F).obj.map (homOfLE (le_top : U ≤ ⊤)).op := by
  have : Mono (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app F).hom.app (op U)) := by
    rw [← _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso_hom_ι X V U F]
    infer_instance
  apply (cancel_mono (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app F).hom.app (op U))).1
  rw [Category.assoc, sheafSectionsBetweenOpensGlobalIso_hom_inclusion]
  have hι := ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app F).hom.naturality
    (homOfLE (le_top : U ≤ ⊤)).op
  rw [hι, ← Category.assoc]
  have hg : ((_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.toSheafSectionsBetweenOpens X h).app F).hom.app (op ⊤) ≫
      ((sheafSectionsBetweenOpensInclusion X h).app F).hom.app (op ⊤) =
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X V).app F).hom.app (op ⊤) ≫
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app (op ⊤) := by
    change (((_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.toSheafSectionsBetweenOpens X h).app F) ≫
      ((sheafSectionsBetweenOpensInclusion X h).app F)).hom.app (op ⊤) = _
    simp only [_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.toSheafSectionsBetweenOpens, sheafSectionsBetweenOpensInclusion,
      kernel.map, kernel.lift_ι]
    rfl
  rw [hg, Category.assoc]
  congr 1
  change F.obj.map _ ≫ F.obj.map _ = F.obj.map _
  rw [← F.obj.map_comp]
  congr 1

/-- 最后一个复形的等同在取同调之前
就已保持限制映射。 -/
@[reassoc]
theorem nestedSupportRestrictionLastComplexIso_g
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) :
    (_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionSectionsComplexShortComplex X h ⊤ K).g ≫
        (nestedSupportRestrictionLastComplexIso X h K).hom =
      _root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X ℤᵘᵖ
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapHomologicalComplex ℤᵘᵖ).obj K)
        (homOfLE (le_top : U ≤ ⊤)) := by
  ext n : 1
  exact toSheafSectionsBetweenOpens_global_comparison X h (K.X n)

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.NestedOnOpen

/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.NestedOnOpen
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.FlasqueComparison

namespace OAI.AlgebraicTopology.Support.FiniteFiltrationVanishing

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 利用闭支撑的有限滤过推导消失性

对于逐项为松层的系数复形，两个嵌套支撑的局部化序列在每个
开集上都是短正合列。因此，借助以空支撑为末项的有限
滤过，可从各个开层片上上同调的消失性推出整个支撑上
的上同调消失性。各层片上的消失性是此一般引理的明确假设，
此处未断言任何纯性定理或维数定理。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u})

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 限制到整个空间的映射在每个开集的截面群上
均为同构。 -/
theorem toOpenRestrictionPushforward_top_app_isIso
    (F : Sheaf AddCommGrpCat.{u} X) (W : Opens X) :
    IsIso (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F).hom.app (op W)) := by
  have hw : _root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.openRestrictionImage X ⊤ W = W := by
    simpa only [inf_top_eq] using Opens.functor_map_eq_inf (⊤ : Opens X) W
  have heq : (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F).hom.app (op W)) =
      F.obj.map (eqToHom (congrArg op hw.symm)) := by
    change F.obj.map _ = F.obj.map _
    congr 1
  rw [heq]
  infer_instance

/-- 限制到整个空间的态射是层同构。 -/
theorem toOpenRestrictionPushforward_top_isIso (F : Sheaf AddCommGrpCat.{u} X) :
    IsIso ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F) := by
  let : ∀ W, IsIso (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F).hom.app W) :=
    fun W => toOpenRestrictionPushforward_top_app_isIso X F W.unop
  let : IsIso ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F).hom :=
    NatIso.isIso_of_isIso_app _
  let : IsIso ((forget AddCommGrpCat.{u} X).map
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F)) := by
    change IsIso ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F).hom
    infer_instance
  exact isIso_of_reflects_iso ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F)
    (forget AddCommGrpCat.{u} X)

/-- 用来定义空支撑截面的核为零。 -/
theorem isZero_sheafSectionsSupportedOutside_top (F : Sheaf AddCommGrpCat.{u} X) :
    IsZero ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X ⊤).obj F) := by
  let := toOpenRestrictionPushforward_top_isIso X F
  exact isZero_kernel_of_mono ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X ⊤).app F)

/-- 特别地，对任意系数，空支撑的截面复形的上同调
均为零。 -/
theorem supportedSections_top_homology_isZero (W : Opens X)
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W).mapHomologicalComplex ℤᵘᵖ).obj
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X ⊤).mapHomologicalComplex ℤᵘᵖ).obj K)).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W).map_isZero
      (isZero_sheafSectionsSupportedOutside_top X (K.X n)))

variable {U V : Opens X} (h : V ≤ U)

/-- 只要系数层是松层，嵌套支撑的序列在每个开集上就是短正合列。 -/
theorem nestedSupportRestrictionSectionsShortComplex_shortExact_of_flasque
    (W : Opens X) (F : Sheaf AddCommGrpCat.{u} X) [F.IsFlasque] :
    ((_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionShortComplex X h F).map (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W)).ShortExact := by
  rw [_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionShortComplex_eq]
  let : Epi ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W).map ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F)) :=
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.toOpenRestrictionPushforward_app_epi X U F W
  exact _root_.OAI.CategoryTheory.Abelian.KernelCompositionShortExact.kernelFactorizationShortComplex_map_shortExact _ _ _ _ _

/-- 松层的截面复形所对应的同一正合列。 -/
theorem nestedSupportRestrictionSectionsComplexShortComplex_shortExact_of_flasque
    (W : Opens X) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)
    (hK : ∀ n, (K.X n).IsFlasque) :
    (_root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionSectionsComplexShortComplex X h W K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact nestedSupportRestrictionSectionsShortComplex_shortExact_of_flasque X h W (K.X n)

include h in
/-- 较小支撑上及开层片上的上同调消失，
则较大支撑上同一次数的上同调也消失。 -/
theorem nestedSupportRestriction_middle_homology_isZero
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)
    (hK : ∀ n, (K.X n).IsFlasque) (n : ℤ)
    (hsmall : IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X ⊤).mapHomologicalComplex ℤᵘᵖ).obj
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).obj K)).homology n))
    (hlayer : IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).obj
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapHomologicalComplex ℤᵘᵖ).obj K)).homology n)) :
    IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X ⊤).mapHomologicalComplex ℤᵘᵖ).obj
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapHomologicalComplex ℤᵘᵖ).obj K)).homology n) := by
  let S := _root_.OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionSectionsComplexShortComplex X h ⊤ K
  have hS := nestedSupportRestrictionSectionsComplexShortComplex_shortExact_of_flasque X h ⊤ K hK
  have hlast : IsZero (S.X₃.homology n) := hlayer.of_iso
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso
      (_root_.OAI.AlgebraicTopology.Support.NestedOnOpen.TopCat.Sheaf.nestedSupportRestrictionLastComplexIso X h K))
  exact (hS.homology_exact₂ n).isZero_X₂
    (hsmall.eq_zero_of_src _) (hlast.eq_zero_of_tgt _)

/-- 给定以整个空间为末项的有限递增开补集序列，
若各开层片上的上同调消失，则每个相应闭支撑上的上同调
均消失。归纳过程只用到局部化
序列，关于各层片的假设仍须用几何方法验证。 -/
theorem finiteNestedSupport_homology_isZero
    (O : ℕ → Opens X) (hO : Monotone O) (N : ℕ) (hN : O N = ⊤)
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)
    (hK : ∀ n, (K.X n).IsFlasque) (n : ℤ)
    (hlayer : ∀ k, k < N → IsZero
      ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X (O (k + 1))).mapHomologicalComplex ℤᵘᵖ).obj
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X (O k)).mapHomologicalComplex ℤᵘᵖ).obj K)).homology n))
    (k : ℕ) (hk : k ≤ N) :
    IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X ⊤).mapHomologicalComplex ℤᵘᵖ).obj
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X (O k)).mapHomologicalComplex ℤᵘᵖ).obj K)).homology n) := by
  induction hk using Nat.decreasingInduction with
  | self =>
      rw [hN]
      exact supportedSections_top_homology_isZero X ⊤ K n
  | of_succ k hk ih =>
      exact nestedSupportRestriction_middle_homology_isZero X
        (hO (Nat.le_succ k)) K hK n ih (hlayer k (by omega))

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.FiniteFiltrationVanishing

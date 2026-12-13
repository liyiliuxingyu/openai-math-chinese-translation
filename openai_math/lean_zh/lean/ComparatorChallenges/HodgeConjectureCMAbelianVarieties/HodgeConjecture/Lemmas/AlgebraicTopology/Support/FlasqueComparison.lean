/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.CohomologyStalkVanishing
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenRestriction
import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.ShortExactQuasiIso

namespace OAI.AlgebraicTopology.Support.FlasqueComparison

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 松层分解之间的比较在局部截面上的作用

下有界且逐项为松层的复形之间的拟同构在每个开集上
仍为拟同构。证明时先限制到该开集，再利用
松层的整体截面定理。因此，在任意连续映射下，
它的直像都是层复形的拟同构。此定理针对松层模型，
并未断言任意直像函子都是正合的。

系数层为松层时，局部化序列在每个开集上均为短正合列，
因而即使采用奇异上链的松层模型，也可用带支撑的
截面复形计算限制映射的纤维。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u}) (U : Opens X)

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开集。此自然同构将阿贝尔群层
限制到空间 `U` 后的整体截面与原来在
开子集 `U` 上的截面等同。 -/
def openRestrictionGlobalSectionsIso :
    U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u} ⋙
        _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of U) ≅
      _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U :=
  NatIso.ofComponents (fun F =>
    F.obj.mapIso (eqToIso (congrArg op (Opens.isOpenEmbedding_obj_top U)))) (fun {_ _} f =>
      (f.hom.naturality (eqToHom (congrArg op (Opens.isOpenEmbedding_obj_top U)))).symm)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 在开集上取截面保持下有界且逐项为松层的复形之间
的拟同构。 -/
theorem supportEvaluation_map_quasiIso_of_flasque
    {K L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L) [QuasiIso f]
    (nK nL : ℤ) [K.IsStrictlyGE nK] [L.IsStrictlyGE nL]
    (hK : ∀ n, (K.X n).IsFlasque) (hL : ∀ n, (L.X n).IsFlasque) :
    QuasiIso (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).map f) := by
  let R := U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}
  let Γ := _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of U)
  let K' : CochainComplex (Sheaf AddCommGrpCat.{u} (TopCat.of U)) ℤ :=
    (R.mapHomologicalComplex ℤᵘᵖ).obj K
  let L' : CochainComplex (Sheaf AddCommGrpCat.{u} (TopCat.of U)) ℤ :=
    (R.mapHomologicalComplex ℤᵘᵖ).obj L
  let f' : K' ⟶ L' := (R.mapHomologicalComplex ℤᵘᵖ).map f
  let : QuasiIso f' := _root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.openSheafRestriction_map_quasiIso X U f
  have hK' (n : ℤ) : (K'.X n).IsFlasque := by
    let : (K.X n).IsFlasque := hK n
    exact _root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.openSheafRestriction_isFlasque X U _
  have hL' (n : ℤ) : (L'.X n).IsFlasque := by
    let : (L.X n).IsFlasque := hL n
    exact _root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.openSheafRestriction_isFlasque X U _
  let : QuasiIso ((Γ.mapHomologicalComplex ℤᵘᵖ).map f') :=
    _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsComplex_map_quasiIso f' nK nL hK' hL'
  let e := NatIso.mapHomologicalComplex (openRestrictionGlobalSectionsIso X U) ℤᵘᵖ
  apply (quasiIso_iff_of_arrow_mk_iso ((Γ.mapHomologicalComplex ℤᵘᵖ).map f')
    (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).map f)
    (Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality f).symm)).mp
  infer_instance

/-- 松层的局部化序列在每个开集上均为短正合列。 -/
lemma supportRestrictionSectionsShortComplex_shortExact_of_flasque (V : Opens X)
    (F : Sheaf AddCommGrpCat.{u} X) [F.IsFlasque] :
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsExact.TopCat.Sheaf.supportRestrictionSectionsShortComplex X U V F).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _
    (KernelFork.mapIsLimit _ (kernelIsKernel _) (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V))
  mono_f := mono_of_isLimit_fork
    (KernelFork.mapIsLimit _ (kernelIsKernel _) (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V))
  epi_g := _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.toOpenRestrictionPushforward_app_epi X U F V

/-- 只要逐项为松层，截面复形的局部化序列
就是短正合列。 -/
lemma supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque
    (V : Opens X) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)
    (hK : ∀ n, (K.X n).IsFlasque) :
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex X U V K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact supportRestrictionSectionsShortComplex_shortExact_of_flasque X U V (K.X n)

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开集，`f : K → L` 为以整数为指标的层
复形之间的映射。这里给出从 `Γ_{X \ U}(K) → K → j_*(K|_U)` 到
`L` 所对应的同类序列的映射，它由 `f` 分别作用于带支撑截面、全体截面和限制后的截面诱导。 -/
def supportRestrictionComplexShortComplexMap
    {K L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionComplexShortComplex X U K ⟶
      _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionComplexShortComplex X U L where
  τ₁ := ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).map f
  τ₂ := f
  τ₃ := ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U).mapHomologicalComplex ℤᵘᵖ).map f
  comm₁₂ := by
    ext n
    exact (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).naturality (f.f n)
  comm₂₃ := by
    ext n
    exact (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).naturality (f.f n)

/-- 对下有界松层模型之间的拟同构取带支撑截面，
在每个开集上得到的都是拟同构。 -/
theorem supportedSections_map_quasiIso_of_flasque
    (V : Opens X) {K L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ}
    (f : K ⟶ L) [QuasiIso f] (nK nL : ℤ) [K.IsStrictlyGE nK] [L.IsStrictlyGE nL]
    (hK : ∀ n, (K.X n).IsFlasque) (hL : ∀ n, (L.X n).IsFlasque) :
    QuasiIso (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).map
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).map f)) := by
  let φ := (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).mapShortComplex).map
    (supportRestrictionComplexShortComplexMap X U f)
  have h₂ : QuasiIso φ.τ₂ :=
    supportEvaluation_map_quasiIso_of_flasque X V f nK nL hK hL
  have h₃ : QuasiIso φ.τ₃ := by
    change QuasiIso (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X
      (U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V))).mapHomologicalComplex
        ℤᵘᵖ).map f)
    exact supportEvaluation_map_quasiIso_of_flasque X _ f nK nL hK hL
  exact _root_.OAI.Algebra.Homology.ShortExactQuasiIso.CochainComplex.quasiIso_first_of_shortExact φ
    (supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque X U V K hK)
    (supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque X U V L hL)

/-- 逐项取带支撑截面保持下有界松层模型之间的拟同构，
这一点可由相应的截面复形检验。 -/
theorem sheafSectionsSupportedOutside_map_quasiIso_of_flasque
    {K L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ}
    (f : K ⟶ L) [QuasiIso f] (nK nL : ℤ) [K.IsStrictlyGE nK] [L.IsStrictlyGE nL]
    (hK : ∀ n, (K.X n).IsFlasque) (hL : ∀ n, (L.X n).IsFlasque) :
    QuasiIso (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).map f) := by
  apply _root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs.TopCat.quasiIso_of_cofinal_section_quasiIso
  exact fun x V hxV =>
    ⟨V, le_rfl, hxV, supportedSections_map_quasiIso_of_flasque X U V f nK nL hK hL⟩

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.FlasqueComparison

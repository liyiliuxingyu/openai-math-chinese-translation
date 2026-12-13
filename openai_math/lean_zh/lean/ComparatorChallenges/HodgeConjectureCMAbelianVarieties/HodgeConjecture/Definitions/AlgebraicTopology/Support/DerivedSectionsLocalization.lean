/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSections
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.InjectiveFlasque
import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.MappingCoconeShortExact

namespace OAI.AlgebraicTopology.Support.DerivedSectionsLocalization

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 内射系数复形上的局部化序列

对于内射系数层，用来定义支撑包含于 `U` 之外的截面的核，
与系数层及其限制后的直像构成短正合列，其中
满射性来自内射层的松层性质。在任意开集上求值后，该序列
仍为短正合列，由此得到局部化计算中的带支撑
截面复形。与映射余锥的比较映射是由其到系数复形的投影
归一化的拟同构。所得同构由 `D⁺` 上的右导出函子
及它们在下有界内射模型上的典范单位构造，
再通过全包含函子 `D⁺ → D` 在 `D` 中表示出来。

为将这些纤维与有理常值层的限制映射锥模型等同，必须在
环境空间上内射模型的限制与在补集上独立选定的内射解消之间
给出归一化的比较。这一比较另作陈述。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u}) (U : Opens X)

/-- 对于为松层的系数层，每个开集上的限制映射都是满射。 -/
instance toOpenRestrictionPushforward_app_epi (F : Sheaf AddCommGrpCat.{u} X)
    [F.IsFlasque] (V : Opens X) :
    Epi (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app (op V)) := by
  change Epi (F.obj.map _)
  infer_instance

instance toOpenRestrictionPushforward_epi (F : Sheaf AddCommGrpCat.{u} X)
    [F.IsFlasque] : Epi ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F) := by
  let : ∀ V, Epi (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app V) :=
    fun V => toOpenRestrictionPushforward_app_epi X U F V.unop
  have : Epi ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom :=
    NatTrans.epi_of_epi_app _
  exact (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat).epi_of_epi_map this

/-- 设 `X` 为拓扑空间，`V ⊆ X` 为开集。此函子将阿贝尔群层
`F` 送至其截面群 `F(V)`，并在 `V` 上对层态射求值。 -/
def supportEvaluation (V : Opens X) : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat ⋙
    (evaluation _ AddCommGrpCat).obj (op V)

instance (V : Opens X) : (supportEvaluation X V).Additive where
  map_add := by intros; rfl

set_option backward.isDefEq.respectTransparency false in
instance (V : Opens X) :
    PreservesLimitsOfShape WalkingParallelPair (supportEvaluation X V) :=
  comp_preservesLimitsOfShape
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V))

instance : (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U).Additive where
  map_add := by intros; rfl

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开集，`K` 为以整数为指标的
阿贝尔群层复形。这里逐次构造序列 `Γ_{X \ U}(K) → K → j_*(K|_U)`，
其中 `j : U → X` 为包含映射。第一个映射是将 `U` 上为零的截面纳入全体截面的映射，
第二个映射将截面限制到 `U`，因而两者的复合为零。 -/
def supportRestrictionComplexShortComplex
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) :
    -- 序列 `Γ_{X \ U}(K) → K → j_*(K|_U)`。
    ShortComplex (CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) :=
  ShortComplex.mk
    (show ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).obj K ⟶ K from
      { f n := (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app (K.X n)
        comm' i j h := ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).naturality (K.d i j)).symm })
    (show K ⟶ ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U).mapHomologicalComplex ℤᵘᵖ).obj K from
      { f n := (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app (K.X n)
        comm' i j h := ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).naturality (K.d i j)).symm })
    (by ext n; exact _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion_restriction X U (K.X n))

/-- 设 `X` 为拓扑空间，`U` 和 `V` 为开子集，`K` 为 `X` 上以整数为指标的
阿贝尔群层复形。在 `V` 上取截面，得到复形的序列 `Γ_{X \ U}(V, K) → K(V) →
(j_*(K|_U))(V)`。首项由在 `V ∩ U` 上为零的截面组成，
末项可与 `K(V ∩ U)` 等同。 -/
def supportRestrictionSectionsComplexShortComplex (V : Opens X)
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ) :=
  (supportRestrictionComplexShortComplex X U K).map
    ((supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ)

local instance derivedSupportLocalizationSheafDerivedCategory :
    HasDerivedCategory (Sheaf AddCommGrpCat.{u} X) :=
  HasDerivedCategory.standard (Sheaf AddCommGrpCat.{u} X)

local instance derivedSupportLocalizationGroupDerivedCategory : HasDerivedCategory AddCommGrpCat.{u} :=
  HasDerivedCategory.standard AddCommGrpCat.{u}

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.DerivedSectionsLocalization

/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.SectionRestrictionCone
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.SingularFlasqueModel
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.CochainOpenCone
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FlattenedSupport

namespace OAI.AlgebraicTopology.Support.SingularSectionCohomology

/-!
# 任意开集上带支撑的奇异截面上同调

在任意开邻域上，将奇异上链层的限制映射的核与相对奇异
上同调所对应的空间对作比较。这一构造依次复合了松层的核与锥之间的
比较、分次的典范比较及由层化单位给出的锥之间的比较。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

section
namespace Singular

variable (X : TopCat.{0})

/-- 设 `X` 为拓扑空间，`S ⊆ X` 为闭集，`V ⊆ X` 为开集。此同胚将
`X` 的子空间 `V ∩ (X \ S)` 与 `V` 的子空间 `{v ∈ V | v ∉ S}` 等同，
且保持每个底层点不变。 -/
def openIntersectionSupportComplementHomeomorph (S : Set X) (hS : IsClosed S) (V : Opens X) :
    ↥(V ⊓ (⟨Sᶜ, hS.isOpen_compl⟩ : Opens X)) ≃ₜ {v : V | v.1 ∉ S} where
  toEquiv := (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ V) (· ∉ S)).symm
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- 设 `X` 为拓扑空间，`S ⊆ X` 为闭集，`V ⊆ X` 为开集。这里将空间对 `(V,
V ∩ (X \ S))` 与 `(V, V \ S)` 等同，在两个空间的底层点上均按恒等映射作用。 -/
def openIntersectionPairIsoSupportComplement (S : Set X) (hS : IsClosed S) (V : Opens X) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X (Opens.infLELeft V (⟨Sᶜ, hS.isOpen_compl⟩ : Opens X)) ≅
      _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (V : Set X) S where
  hom := TopPair.ofHom (𝟙 (TopCat.of V))
    (TopCat.ofHom ⟨openIntersectionSupportComplementHomeomorph X S hS V,
      (openIntersectionSupportComplementHomeomorph X S hS V).continuous⟩) rfl
  inv := TopPair.ofHom (𝟙 (TopCat.of V))
    (TopCat.ofHom ⟨(openIntersectionSupportComplementHomeomorph X S hS V).symm,
      (openIntersectionSupportComplementHomeomorph X S hS V).symm.continuous⟩) rfl
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext w <;> rfl
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext w <;> rfl

variable [T2Space X] [∀ V : Opens X, ParacompactSpace V] (U V : Opens X)

/-- 设 `X` 为 Hausdorff 拓扑空间，其每个开子集均仿紧。设 `U`、`V`
为开集，`C^•` 为层化后的有理系数奇异上链复形。`V` 上在
`V ∩ U` 上为零的截面构成一个子复形。此加法同构将其 `n` 次
上同调与相对奇异上同调 `H^n(V, V ∩ U; ℚ)` 等同。 -/
def supportedRationalSingularSectionCohomologyEquivRelative (n : ℕ) :
    -- `H^n_{X \ U}(V; ℚ) ≅ H^n(V, V ⊓ U; ℚ)`.
    ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X
      -- 开集 `V` 上的截面。
      V).mapHomologicalComplex ℤᵘᵖ).obj
      -- 对奇异上链层复形施以 `Γ_{X \ U}`。
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X U))).homology (n : ℤ) ≃+
        -- 空间对 `(V, V ⊓ U)` 的 `H^n`。
        _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X (Opens.infLELeft V U)) n :=
  (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.supportedSectionHomologyIsoRestrictionCone X U V
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.rationalSingularCochainComplex X) (fun _ => inferInstance) (n : ℤ)).addCommGroupIsoToAddEquiv
    |>.trans <|
  (HomologicalComplex.homologyMapIso
    (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestrictionExtendConeIso X
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex ℚ X) (Opens.infLELeft V U))
        ((n : ℤ) - 1)).addCommGroupIsoToAddEquiv
    |>.trans (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionConeCohomologyEquivRelative X (Opens.infLELeft V U) n)

/-- 设 `X` 为 Hausdorff 拓扑空间，其每个开子集均仿紧。设 `S ⊆ X` 为闭集，
`V ⊆ X` 为开集。对层化后的有理系数奇异上链，取 `V` 上支撑于
`S` 的截面。这里将其 `n` 次上同调与相对奇异上同调 `H^n(V,
V \ S; ℚ)` 等同。 -/
def supportedRationalSingularSectionCohomologyEquivSupportComplement
    (S : Set X) (hS : IsClosed S) (V : Opens X) (n : ℕ) :
    -- `H^n_S(V; ℚ) ≅ H^n(V, V \ S; ℚ)`.
    ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X
      -- 开集 `V` 上的截面。
      V).mapHomologicalComplex ℤᵘᵖ).obj
      -- 对奇异上链层复形施以 `Γ_S`。
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X ⟨Sᶜ, hS.isOpen_compl⟩))).homology (n : ℤ) ≃+
        -- 空间对 `(V, V \ S)` 的 `H^n`。
        _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (V : Set X) S) n :=
  (supportedRationalSingularSectionCohomologyEquivRelative X ⟨Sᶜ, hS.isOpen_compl⟩ V n).trans
    (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualIso ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).mapIso
        (openIntersectionPairIsoSupportComplement X S hS V).symm))).toLinearEquiv.toAddEquiv)

end Singular
end

end

end OAI.AlgebraicTopology.Support.SingularSectionCohomology

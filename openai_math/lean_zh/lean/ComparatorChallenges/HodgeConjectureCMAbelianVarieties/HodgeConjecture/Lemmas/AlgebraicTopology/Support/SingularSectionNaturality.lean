/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.SectionRestrictionConeNaturality
import HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularSectionCohomology
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainOpenConeNaturality
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.RelativeCohomologySheaf

namespace OAI.AlgebraicTopology.Support.SingularSectionNaturality

/-! # 带支撑奇异截面的相对上同调的自然性 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

section
namespace Singular

open _root_.TopCat.Sheaf

variable (X : TopCat.{0}) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
  (U : Opens X) {V W : Opens X} (a : W ⟶ V)

/-- 设 `X` 为 Hausdorff 空间，其每个开子集均仿紧，且 `U,V ⊆ X` 为开集。用 `C^•`
表示层化后的有理系数奇异上链复形。这里将 `H^n(Γ(V, Γ_{X \ U}(C^•)))` 与
`H^{n-1}(Cone(C^•(V) → C^•(V ∩ U)))` 等同，所用的是限制映射的核的包含映射
以及到整数次的延拓。 -/
def supportedSingularSectionConeHomologyIso (V : Opens X) (n : ℤ) :
    ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X U))).homology n ≅
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionCone ℚ X (Opens.infLELeft V U)).homology (n - 1) :=
  _root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.supportedSectionHomologyIsoRestrictionCone X U V (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.rationalSingularCochainComplex X)
    (fun _ => inferInstance) n ≪≫
  HomologicalComplex.homologyMapIso (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestrictionExtendConeIso X
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex ℚ X) (Opens.infLELeft V U)) (n - 1)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- 从带支撑截面的核到奇异上链映射锥的比较保持开集上的限制。 -/
@[reassoc]
lemma supportedSingularSectionConeHomologyIso_naturality (n : ℤ) :
    HomologicalComplex.homologyMap
      (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X ℤᵘᵖ (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X U) a) n ≫
      (supportedSingularSectionConeHomologyIso X U W n).hom =
    (supportedSingularSectionConeHomologyIso X U V n).hom ≫
      HomologicalComplex.homologyMap
        (_root_.OAI.AlgebraicTopology.Singular.CochainOpenConeNaturality.openSingularSheafRestrictionConeMap ℚ X (Opens.infLELeft V U) (Opens.infLELeft W U)
          a (homOfLE (inf_le_inf_right U (leOfHom a)))) (n - 1) := by
  dsimp only [supportedSingularSectionConeHomologyIso, Iso.trans_hom]
  change HomologicalComplex.homologyMap
      (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionConeNaturality.TopCat.Sheaf.supportRestrictionSectionsComplexMap X U (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.rationalSingularCochainComplex X) a).τ₁ n ≫
      ((_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.supportedSectionHomologyIsoRestrictionCone X U W (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.rationalSingularCochainComplex X)
        (fun _ => inferInstance) n).hom ≫ _) = _
  rw [_root_.OAI.AlgebraicTopology.Support.SectionRestrictionConeNaturality.TopCat.Sheaf.supportedSectionHomologyIsoRestrictionCone_naturality_assoc X U
    (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.rationalSingularCochainComplex X) a]
  simp only [Category.assoc]
  congr 1
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat ℤᵘᵖ (n - 1)
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [← H.map_comp, ← H.map_comp]
  exact congrArg H.map (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionConeNaturality.TopCat.Sheaf.sectionComplexRestrictionExtendConeIso_naturality X
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex ℚ X) (Opens.infLELeft V U) (Opens.infLELeft W U)
    a (homOfLE (inf_le_inf_right U (leOfHom a))))

/-- 从带支撑截面到相对上同调的整个等价关于限制映射的自然性。 -/
lemma supportedRationalSingularSectionCohomologyEquivRelative_naturality
    (n : ℕ)
    (z : ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X U))).homology (n : ℤ)) :
    _root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivRelative X U W n
      (HomologicalComplex.homologyMap
        (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X ℤᵘᵖ (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X U) a)
          (n : ℤ) z) =
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
      (_root_.OAI.AlgebraicTopology.Singular.CochainOpenConeNaturality.openInclusionPairMap X (Opens.infLELeft V U) (Opens.infLELeft W U)
        a (homOfLE (inf_le_inf_right U (leOfHom a))))
      (_root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivRelative X U V n z) := by
  change _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionConeCohomologyEquivRelative X (Opens.infLELeft W U) n
      ((supportedSingularSectionConeHomologyIso X U W (n : ℤ)).hom
        (HomologicalComplex.homologyMap
          (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X ℤᵘᵖ (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X U) a)
            (n : ℤ) z)) = _
  have h := congrArg (fun f => f z)
    (supportedSingularSectionConeHomologyIso_naturality X U a (n : ℤ))
  change (supportedSingularSectionConeHomologyIso X U W (n : ℤ)).hom
      (HomologicalComplex.homologyMap
        (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X ℤᵘᵖ (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X U) a)
          (n : ℤ) z) =
    HomologicalComplex.homologyMap
      (_root_.OAI.AlgebraicTopology.Singular.CochainOpenConeNaturality.openSingularSheafRestrictionConeMap ℚ X (Opens.infLELeft V U) (Opens.infLELeft W U)
        a (homOfLE (inf_le_inf_right U (leOfHom a)))) ((n : ℤ) - 1)
      ((supportedSingularSectionConeHomologyIso X U V (n : ℤ)).hom z) at h
  rw [h]
  exact _root_.OAI.AlgebraicTopology.Singular.CochainOpenConeNaturality.openSingularSheafRestrictionConeCohomologyEquivRelative_naturality X
    (Opens.infLELeft V U) (Opens.infLELeft W U) a
    (homOfLE (inf_le_inf_right U (leOfHom a))) n _

/-- 最终的支撑补集比较保持环境开集上的限制。 -/
lemma supportedRationalSingularSectionCohomologyEquivSupportComplement_naturality
    (S : Set X) (hS : IsClosed S) {V W : Opens X} (a : W ⟶ V) (n : ℕ)
    (z : ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X ⟨Sᶜ, hS.isOpen_compl⟩))).homology (n : ℤ)) :
    _root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement X S hS W n
      (HomologicalComplex.homologyMap
        (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X ℤᵘᵖ
          (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X ⟨Sᶜ, hS.isOpen_compl⟩) a) (n : ℤ) z) =
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
      (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap
        (W := (W : Set X)) (V := (V : Set X)) (leOfHom a) S)
      (_root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement X S hS V n z) := by
  change _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n (_root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.openIntersectionPairIsoSupportComplement X S hS W).inv
      (_root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivRelative X _ W n _) =
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n _
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n (_root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.openIntersectionPairIsoSupportComplement X S hS V).inv
        (_root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivRelative X _ V n z))
  rw [supportedRationalSingularSectionCohomologyEquivRelative_naturality,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeCohomologyMap_comp,
    ← _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeCohomologyMap_comp]
  congr 2

end Singular
end

end

end OAI.AlgebraicTopology.Support.SingularSectionNaturality

/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.SingularSectionNaturality
import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.CohomologySection

namespace OAI.AlgebraicTopology.Support.SingularCohomologySheafComparison

open scoped OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 带支撑的奇异上同调层与局部相对上同调

关于限制映射自然的局部比较给出一个预层同构。利用层化的正合性
及其余单位，可将所得层化与通过核定义的带支撑奇异复形的
上同调层等同。局部类及单位所满足的等式确定了这一等同，
其中包括短正合列提升所采用的正号归一化。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u}) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 求值与同调之间的典范比较保持开集上的限制。 -/
@[reassoc]
lemma sectionCohomologyPresheafOnOpenIso_inv_naturality
    (n : ℤ) {V W : Opens X} (a : W ⟶ V) :
    (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X K n).map a.op ≫
      (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheafOnOpenIso X K n W).inv =
    (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheafOnOpenIso X K n V).inv ≫
      homologyMap (_root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X ℤᵘᵖ K a) n := by
  let P : CochainComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ :=
    ((forget AddCommGrpCat.{u} X).mapHomologicalComplex ℤᵘᵖ).obj K
  let S : ShortComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) := P.sc n
  change ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).map a.op).app S.homology ≫
      (S.mapHomologyIso ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op W))).inv =
    (S.mapHomologyIso ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V))).inv ≫
      ShortComplex.homologyMap
        (S.mapNatTrans ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).map a.op))
  rw [NatTrans.app_homology]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Sheaf
end TopCat

section
namespace Singular

open _root_.OAI.AlgebraicTopology.Support.SingularCohomologySheafComparison.TopCat.Sheaf

variable (X : TopCat.{0}) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
  (S : Set X) (hS : IsClosed S) (n : ℕ)

/-- 设 `X` 为 Hausdorff 拓扑空间，其每个开子集均仿紧。设 `S ⊆ X` 为闭集，
`n` 为自然数。此预层同构将 `V ↦ H^n(Γ(V, Γ_S(C^•)))`
与 `V ↦ H^n(V, V \ S; ℚ)` 等同。这里 `C^•` 为层化后的有理系数奇异上链复形，
`Γ_S` 取由在 `S` 外为零的截面构成的子层。 -/
def supportedSingularCohomologyPresheafIsoRelative :
    -- `V ↦ H^n_S(V; ℚ)` 就是预层 `V ↦ H^n(V, V \ S; ℚ)`。
    _root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X
      -- 对奇异上链层复形施以 `Γ_S`。
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X ⟨Sᶜ, hS.isOpen_compl⟩) (n : ℤ) ≅
        _root_.OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular.supportRelativeCohomologyPresheaf X S n :=
  NatIso.ofComponents (fun V =>
    (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheafOnOpenIso X
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X ⟨Sᶜ, hS.isOpen_compl⟩) (n : ℤ) V.unop).symm ≪≫
      (_root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement X S hS V.unop n).toAddCommGrpIso) (by
    intro V W a
    apply ConcreteCategory.hom_ext
    intro z
    let K := _root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X ⟨Sᶜ, hS.isOpen_compl⟩
    change _root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement X S hS W.unop n
        ((_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheafOnOpenIso X K (n : ℤ) W.unop).inv
          ((_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X K (n : ℤ)).map a z)) =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
        (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap
          (W := (W.unop : Set X)) (V := (V.unop : Set X)) (leOfHom a.unop) S)
        (_root_.OAI.AlgebraicTopology.Support.SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement X S hS V.unop n
          ((_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheafOnOpenIso X K (n : ℤ) V.unop).inv z))
    have h := ConcreteCategory.congr_hom
      (_root_.OAI.AlgebraicTopology.Support.SingularCohomologySheafComparison.TopCat.Sheaf.sectionCohomologyPresheafOnOpenIso_inv_naturality X K (n : ℤ) a.unop) z
    simp only [ConcreteCategory.comp_apply, Quiver.Hom.op_unop] at h
    rw [h]
    exact _root_.OAI.AlgebraicTopology.Support.SingularSectionNaturality.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement_naturality
      X S hS a.unop n _)

/-- 设 `X` 为 Hausdorff 拓扑空间，其每个开子集均仿紧。设 `S ⊆ X` 为闭集，
`C^•` 为层化后的有理系数奇异上链复形。逐项取由支撑于 `S` 的截面构成的子层，
所得复形的 `n` 次上同调层可与有理系数相对奇异上同调预层 `V
↦ H^n(V, V \ S; ℚ)` 的层化等同。 -/
def supportedSingularCohomologySheafIsoRelative :
    -- `Γ_S(C^•_sing)` 的第 `n` 个上同调层。
    (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X
      -- 开集 `X \ S`。
      ⟨Sᶜ, hS.isOpen_compl⟩).homology (n : ℤ) ≅
      𝓗_[S]^n(X; ℚ) :=
  (_root_.OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat.sectionCohomologyPresheafSheafificationIso X
    (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X ⟨Sᶜ, hS.isOpen_compl⟩) (n : ℤ)).symm ≪≫
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).mapIso
    (supportedSingularCohomologyPresheafIsoRelative X S hS n)

end Singular
end

end

end OAI.AlgebraicTopology.Support.SingularCohomologySheafComparison

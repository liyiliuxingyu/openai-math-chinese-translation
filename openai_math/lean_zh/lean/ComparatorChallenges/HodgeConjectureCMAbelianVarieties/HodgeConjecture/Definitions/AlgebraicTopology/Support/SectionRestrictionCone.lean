/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.FlasqueSections
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.FlasqueComparison
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend

namespace OAI.AlgebraicTopology.Support.SectionRestrictionCone

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 定义带支撑截面的核与开集间限制映射的锥

当系数复形逐项为松层时，以核定义的带支撑截面复形
经通常的次数平移即可计算从 `V` 到 `V ∩ U` 的限制映射的锥。
箭头之间的等同明确给出了对应于开集之交的映射。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u})

/-- 设 `X` 为拓扑空间，`W ⊆ V` 为开子集。此自然变换在
阿贝尔群层 `F` 处的分量是限制映射 `F(V) → F(W)`。 -/
def supportEvaluationRestriction {V W : Opens X} (i : W ⟶ V) :
    _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V ⟶ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W where
  app F := F.obj.map i.op
  naturality _F _G f := (f.hom.naturality i.op).symm

/-- 设 `X` 为拓扑空间，`W ⊆ V` 为开子集，`K` 为具有任意指定分次的
阿贝尔群层复形。此截面复形之间的映射 `K(V) → K(W)`
在每个次数上对截面作限制。 -/
def sectionComplexRestriction {I : Type*} (c : ComplexShape I)
    (K : HomologicalComplex (Sheaf AddCommGrpCat.{u} X) c)
    {V W : Opens X} (i : W ⟶ V) :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex c).obj K ⟶
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W).mapHomologicalComplex c).obj K :=
  ((supportEvaluationRestriction X i).mapHomologicalComplex c).app K

/-- 截面的限制与从自然数次到整数次的延拓可交换。 -/
theorem sectionComplexRestriction_extend
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
    {V W : Opens X} (i : W ⟶ V) :
    sectionComplexRestriction X ℤᵘᵖ (K.extend ComplexShape.embeddingUpNat) i ≫
      (_root_.OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W) K
        ComplexShape.embeddingUpNat).hom =
      (_root_.OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V) K
        ComplexShape.embeddingUpNat).hom ≫
      HomologicalComplex.extendMap (sectionComplexRestriction X (.up ℕ) K i)
        ComplexShape.embeddingUpNat :=
  _root_.OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso_natTrans (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V) K
    ComplexShape.embeddingUpNat (supportEvaluationRestriction X i)

/-- 设 `X` 为拓扑空间，`W ⊆ V` 为开子集，`K` 为非负次的阿贝尔群层
复形。将限制映射 `K(V) → K(W)` 以零延拓到负次数有两种方式，
所得映射锥典范同构。可先延拓层复形再取截面，
也可先取截面再延拓所得的截面复形。 -/
def sectionComplexRestrictionExtendConeIso
    (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
    {V W : Opens X} (i : W ⟶ V) :
    CochainComplex.mappingCone
      (sectionComplexRestriction X ℤᵘᵖ (K.extend ComplexShape.embeddingUpNat) i) ≅
      CochainComplex.mappingCone
        (HomologicalComplex.extendMap (sectionComplexRestriction X (.up ℕ) K i)
          ComplexShape.embeddingUpNat) :=
  HomologicalComplex.homotopyCofiber.mapArrowIso _ _
    (fun j => ⟨j - 1, ComplexShape.up_mk _ _ (by omega)⟩)
    (Arrow.isoMk
      (_root_.OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V) K
        ComplexShape.embeddingUpNat)
      (_root_.OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W) K
        ComplexShape.embeddingUpNat)
      (sectionComplexRestriction_extend X K i).symm)

variable (U V : Opens X) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 设 `X` 为拓扑空间，`U` 和 `V` 为开子集，`K` 为 `X` 上以整数为指标的
阿贝尔群层复形。对于 `j : U → X`，这里给出逐次同构 `Γ(V,
j_*(K|_U)) ≅ K(V ∩ U)`。由带支撑截面、全体截面和限制后的截面构成的序列中，
这一同构确定了最后一个复形。 -/
def supportRestrictionSectionsIntersectionIso :
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex X U V K).X₃ ≅
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X (V ⊓ U)).mapHomologicalComplex ℤᵘᵖ).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.supportedOutsideIntersectionIso X U V (K.X n))
    (fun n m _ => (K.d n m).hom.naturality
      (eqToHom (congrArg op (Opens.functor_map_eq_inf U V))))

/-- 通过交集给出的等同保持限制箭头。 -/
theorem supportRestrictionSectionsIntersectionIso_restriction :
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex X U V K).g ≫
      (supportRestrictionSectionsIntersectionIso X U V K).hom =
        sectionComplexRestriction X ℤᵘᵖ K (Opens.infLELeft V U) :=
  HomologicalComplex.Hom.ext (funext fun n ↦
    _root_.OAI.AlgebraicTopology.Support.FlasqueSections.TopCat.Sheaf.toOpenRestrictionPushforward_intersection X U V (K.X n))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 设 `X` 为拓扑空间，`U` 和 `V` 为开子集，`K` 为 `X` 上以整数为指标的
阿贝尔群层复形。对于 `j : U → X`，同构 `Γ(V, j_*(K|_U)) ≅ K(V ∩ U)`
诱导了从 `K(V) → Γ(V, j_*(K|_U))` 的锥到限制映射
`K(V) → K(V ∩ U)` 的锥的这个同构。 -/
def supportRestrictionSectionsConeIso :
    CochainComplex.mappingCone (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex X U V K).g ≅
      CochainComplex.mappingCone
        (sectionComplexRestriction X ℤᵘᵖ K (Opens.infLELeft V U)) :=
  HomologicalComplex.homotopyCofiber.mapArrowIso _ _
    (fun j => ⟨j - 1, ComplexShape.up_mk _ _ (by omega)⟩)
    (Arrow.isoMk (Iso.refl _) (supportRestrictionSectionsIntersectionIso X U V K)
      (by simpa using (supportRestrictionSectionsIntersectionIso_restriction X U V K).symm))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 设 `X` 为拓扑空间，`U` 和 `V` 为开子集，`K` 为 `X` 上以整数为指标的
阿贝尔群层复形。假设 `K` 的每一项均为松层，因而其限制映射均为
满射。于是 `V` 上在 `V ∩ U` 上为零的截面构成一个满的复形映射的核。
由此得到同构 `H^n(Γ_{X \ U}(V, K)) ≅ H^{n-1}(Cone(K(V) → K(V ∩ U)))`。 -/
def supportedSectionHomologyIsoRestrictionCone
    (hK : ∀ n, (K.X n).IsFlasque) (n : ℤ) :
    -- `H^n(Γ_{X \ U}(V, K)) ≅ H^{n-1}(cone(K(V) → K(V ⊓ U)))`.
    -- `Γ_{X \ U}(V, K)` 是 `Γ_{X \ U}(V, K) → K(V) → K(V ⊓ U)` 的首项。
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex X U V K).X₁.homology n ≅
      (CochainComplex.mappingCone
        -- 限制映射 `K(V) → K(V ⊓ U)`。
        (sectionComplexRestriction X ℤᵘᵖ K (Opens.infLELeft V U))).homology (n - 1) :=
  let S := _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex X U V K
  letI : QuasiIso (_root_.OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S) :=
    _root_.OAI.Algebra.Homology.DerivedCategoryMapOf.CochainComplex.mappingCocone.quasiIso_shiftedLiftShortComplex S
      (_root_.OAI.AlgebraicTopology.Support.FlasqueComparison.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque X U V K hK)
  let e := ((HomologicalComplex.homologyFunctor AddCommGrpCat ℤᵘᵖ 0).shiftIso
    1 (n - 1) n (by omega)).app S.X₁
  e.symm ≪≫
    asIso (HomologicalComplex.homologyMap
      (_root_.OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S) (n - 1)) ≪≫
    HomologicalComplex.homologyMapIso (supportRestrictionSectionsConeIso X U V K) (n - 1)

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.SectionRestrictionCone

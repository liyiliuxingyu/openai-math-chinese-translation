/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.CochainOpenSections

namespace OAI.AlgebraicTopology.Singular.SheafCochainTop

/-!
# 用奇异上链计算任意开集上层化后的上链

以下引理涉及的定义见
`HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.CochainOpenSections`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

section
section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- 开子空间的最大开集在环境空间中的像就是该开集本身。 -/
def openSubspaceImageTopIso (V : Opens X) : V.isOpenEmbedding.functor.obj ⊤ ≅ V :=
  eqToIso (Opens.isOpenEmbedding_obj_top V)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `X` 为拓扑空间。设 `R` 为交换环。给定开集 `V ⊆ X`，
这里将 `X` 上奇异上链预层在 `V` 上的取值与空间 `V` 上的奇异上链
预层在其全空间上的取值等同。二者都是复形 `C^•(V;R)`，
视为阿贝尔群复形。 -/
def openRawSingularCochainComplexIsoGlobal (V : Opens X) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularCochainComplex R X V ≅ _root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.globalRawSingularCochainComplex R (TopCat.of V) :=
  (NatIso.mapHomologicalComplex
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat).mapIso (openSubspaceImageTopIso X V).op)
      (.up ℕ)).app (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex R X) ≪≫
    (((evaluation (Opens (TopCat.of V))ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
      (.up ℕ)).mapIso (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenRestriction.singularCochainPresheafComplexOpenRestrictionIso R X V)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 利用归一化的开集限制，将环境空间的奇异上链层在 `V` 上的截面
与该开集的内蕴奇异上链层的整体截面等同。 -/
def openSingularCochainSheafComplexIsoGlobal (V : Opens X) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularCochainSheafComplex R X V ≅
      _root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.globalSingularCochainSheafComplex R (TopCat.of V) :=
  letI : (TopCat.Sheaf.forget AddCommGrpCat X ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op V)).PreservesZeroMorphisms :=
    inferInstanceAs ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).PreservesZeroMorphisms)
  letI : (TopCat.Sheaf.forget AddCommGrpCat X ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj
        (.op (V.isOpenEmbedding.functor.obj ⊤))).PreservesZeroMorphisms :=
    inferInstanceAs ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X
      (V.isOpenEmbedding.functor.obj ⊤)).PreservesZeroMorphisms)
  (NatIso.mapHomologicalComplex
    (Functor.isoWhiskerLeft (TopCat.Sheaf.forget AddCommGrpCat X)
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat).mapIso (openSubspaceImageTopIso X V).op))
      (.up ℕ)).app (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex R X) ≪≫
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation (TopCat.of V) ⊤).mapHomologicalComplex (.up ℕ)).mapIso
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenRestriction.singularCochainSheafComplexOpenRestrictionIso R X V)

end
end

end

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

section
section

variable (R : Type) [CommRing R] (X : TopCat.{0})

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 内蕴截面与整体截面的比较保持层化单位态射。 -/
@[reassoc]
lemma openRawToSingularCochainSheafComplex_global (V : Opens X) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawToSingularCochainSheafComplex R X V ≫
      (openSingularCochainSheafComplexIsoGlobal R X V).hom =
    (openRawSingularCochainComplexIsoGlobal R X V).hom ≫
      _root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.topOpenToGlobalSingularCochainSheafComplex R (TopCat.of V) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (toSheafify (Opens.grothendieckTopology X) (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).app
      (.op V) ≫
      ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf R X n).obj.map (openSubspaceImageTopIso X V).hom.op ≫
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenRestriction.singularCochainSheafOpenRestrictionIso R X V n).hom.hom.app (.op ⊤)) =
    ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map (openSubspaceImageTopIso X V).hom.op ≫
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenRestriction.singularCochainPresheafOpenRestrictionIso R X V n).hom.app (.op ⊤)) ≫ _
  calc
    _ = (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map (openSubspaceImageTopIso X V).hom.op ≫
        (toSheafify (Opens.grothendieckTopology X)
          (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).app
            (.op (V.isOpenEmbedding.functor.obj ⊤)) ≫
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenRestriction.singularCochainSheafOpenRestrictionIso R X V n).hom.hom.app (.op ⊤) :=
      ((toSheafify (Opens.grothendieckTopology X)
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).naturality_assoc
          (openSubspaceImageTopIso X V).hom.op _).symm
    _ = _ := by
      rw [Category.assoc, _root_.OAI.AlgebraicTopology.Singular.GlobalRestriction.topOpenToGlobalSingularCochainSheafComplex_f]
      exact congrArg
        (fun f => (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map
          (openSubspaceImageTopIso X V).hom.op ≫ f.app (.op ⊤))
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenRestriction.toSheafify_singularCochainSheafOpenRestrictionIso R X V n)

/-- 对环境空间中的任意仿紧 Hausdorff 开集，从未层化的有理系数奇异上链到
奇异上链层截面的映射是拟同构。这里仅对该开集作假设。 -/
theorem openRawToSingularCochainSheafComplex_quasiIso (V : Opens X)
    [ParacompactSpace V] [T2Space V] :
    QuasiIso (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawToSingularCochainSheafComplex ℚ X V) := by
  have := _root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.topOpenToGlobalSingularCochainSheafComplex_quasiIso (Y := TopCat.of V)
  have : QuasiIso
      ((openRawSingularCochainComplexIsoGlobal ℚ X V).hom ≫
        _root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.topOpenToGlobalSingularCochainSheafComplex ℚ (TopCat.of V)) := inferInstance
  rw [← openRawToSingularCochainSheafComplex_global] at this
  exact (quasiIso_iff_comp_right _ _).mp this

/-- 开集上的截面比较映射与限制映射可交换。
这尤其适用于 `W = V ⊓ U` 的情形。 -/
@[reassoc]
lemma openSingularSheafRestriction_naturality {V W : Opens X} (i : W ⟶ V) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawToSingularCochainSheafComplex R X V ≫ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X i =
      _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X i ≫ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawToSingularCochainSheafComplex R X W := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ((toSheafify (Opens.grothendieckTopology X)
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).naturality i.op).symm

end
end

end

end OAI.AlgebraicTopology.Singular.SheafCochainTop

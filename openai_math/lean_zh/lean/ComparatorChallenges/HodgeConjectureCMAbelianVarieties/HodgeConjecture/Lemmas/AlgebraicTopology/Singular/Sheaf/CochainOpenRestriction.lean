/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenSheafification
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain

namespace OAI.AlgebraicTopology.Singular.SheafCochainOpenRestriction

open _root_.AlgebraicTopology

/-! # 奇异上链及其在开子空间上的限制 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

section
section

variable (R : Type u) [CommRing R] (X : TopCat.{u}) (U : Opens X)

/-- 设 `U` 是拓扑空间 `X` 中的开集，`V` 是子空间 `U` 中的开集。这里给出
作为 `U` 的子空间的 `V` 与作为 `X` 的子空间的相应像之间的
拓扑空间同构。两个方向的映射都保持 `X` 中的底层点不变。 -/
def openSubspaceImageIso (V : Opens U) :
    (Opens.toTopCat (TopCat.of U)).obj V ≅
      (Opens.toTopCat X).obj (U.isOpenEmbedding.functor.obj V) :=
  TopCat.isoOfHomeo (U.isOpenEmbedding.toIsEmbedding.homeomorphImage (V : Set U))

@[reassoc]
lemma openSubspaceImageIso_naturality {V W : Opens U} (f : V ⟶ W) :
    (Opens.toTopCat (TopCat.of U)).map f ≫ (openSubspaceImageIso X U W).hom =
      (openSubspaceImageIso X U V).hom ≫
        (Opens.toTopCat X).map (U.isOpenEmbedding.functor.map f) :=
  TopCat.hom_ext rfl

/-- 设 `X` 为拓扑空间。设 `U ⊆ X` 为开集，`R` 为交换环。给定
子空间 `U` 中的开集 `V`，将 `V` 与它在 `X` 中的像等同，便诱导出
以 `R` 为系数的奇异链复形之间的这个同构。 -/
def openSubspaceImageChainIso (V : Opens U) :
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R (TopCat.of U)).obj V ≅
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).obj (U.isOpenEmbedding.functor.obj V) :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapIso
    (openSubspaceImageIso X U V)

@[reassoc]
lemma openSubspaceImageChainIso_naturality {V W : Opens U} (f : V ⟶ W) :
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R (TopCat.of U)).map f ≫
      (openSubspaceImageChainIso R X U W).hom =
    (openSubspaceImageChainIso R X U V).hom ≫
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map (U.isOpenEmbedding.functor.map f) := by
  dsimp only [openSubspaceImageChainIso, _root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor,
    Functor.comp_map, Functor.mapIso_hom]
  rw [← Functor.map_comp, ← Functor.map_comp, openSubspaceImageIso_naturality]

/-- 设 `X` 为拓扑空间。设 `U ⊆ X` 为开集，`R` 为交换环。对每个非负
次数 `n`，这个同构将 `X` 上的 `R` 值奇异
`n` 上链预层在 `U` 上的限制与直接定义在 `U` 上的奇异上链预层等同。
该同构由将 `U` 的各开子集与它在 `X` 中的像等同而诱导。 -/
def singularCochainPresheafOpenRestrictionIso (n : ℕ) :
    U.isOpenEmbedding.functor.op ⋙ _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n ≅
      _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R (TopCat.of U) n :=
  NatIso.ofComponents
    (fun V => (forget₂ (ModuleCat.{u} R) AddCommGrpCat).mapIso
      ((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) n).mapIso
        (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualIso (openSubspaceImageChainIso R X U V.unop))))
    (by
      intro V W f
      ext φ
      change _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X (.op (U.isOpenEmbedding.functor.obj V.unop)) n at φ
      apply LinearMap.ext
      intro c
      exact congrArg φ (ConcreteCategory.congr_hom
        (congrArg (fun g => g.f n)
          (openSubspaceImageChainIso_naturality R X U f.unop)).symm c))

lemma singularCochainPresheafOpenRestrictionIso_coboundary (n : ℕ) :
    Functor.whiskerLeft U.isOpenEmbedding.functor.op (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainCoboundary R X n) ≫
      (singularCochainPresheafOpenRestrictionIso R X U (n + 1)).hom =
    (singularCochainPresheafOpenRestrictionIso R X U n).hom ≫
      _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainCoboundary R (TopCat.of U) n := by
  apply NatTrans.ext
  funext V
  ext φ
  change _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X (.op (U.isOpenEmbedding.functor.obj V.unop)) n at φ
  apply LinearMap.ext
  intro c
  exact congrArg φ (ConcreteCategory.congr_hom
    ((openSubspaceImageChainIso R X U V.unop).hom.comm (n + 1) n) c)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- 设 `X` 为拓扑空间。设 `U ⊆ X` 为开集，`R` 为交换环。这个预层
复形同构将 `X` 上的奇异上链在 `U` 上的限制与直接定义在 `U` 上的奇异上链
等同。每一次都用到了 `U` 的开子集到它在 `X` 中的像的同胚，
这些同构与上边界可交换。 -/
def singularCochainPresheafComplexOpenRestrictionIso :
    (Functor.mapHomologicalComplex
      ((Functor.whiskeringLeft _ _ AddCommGrpCat).obj U.isOpenEmbedding.functor.op)
      (.up ℕ)).obj (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex R X) ≅
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex R (TopCat.of U) :=
  HomologicalComplex.Hom.isoOfComponents (singularCochainPresheafOpenRestrictionIso R X U)
    (by
      intro i j hij
      obtain rfl := hij
      rw [Functor.mapHomologicalComplex_obj_d, _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex_d,
        _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex_d]
      exact (singularCochainPresheafOpenRestrictionIso_coboundary R X U i).symm)

/-- 环境空间的奇异上链层限制到开子空间后，即为该开子空间内蕴的
奇异上链层，这一同构满足单位态射的归一化条件。 -/
def singularCochainSheafOpenRestrictionIso (n : ℕ) :
    (U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf R X n) ≅
      _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf R (TopCat.of U) n :=
  (_root_.OAI.AlgebraicTopology.Sheaf.OpenSheafification.TopCat.openRestrictionSheafificationIso X U (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).symm ≪≫
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat).mapIso
      (singularCochainPresheafOpenRestrictionIso R X U n)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma singularCochainSheafOpenRestrictionIso_coboundary (n : ℕ) :
    (U.isOpenEmbedding.sheafPullback AddCommGrpCat).map
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafCoboundary R X n) ≫
      (singularCochainSheafOpenRestrictionIso R X U (n + 1)).hom =
    (singularCochainSheafOpenRestrictionIso R X U n).hom ≫
      _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafCoboundary R (TopCat.of U) n := by
  apply (cancel_epi (_root_.OAI.AlgebraicTopology.Sheaf.OpenSheafification.TopCat.openRestrictionSheafificationIso X U
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).hom).1
  dsimp only [singularCochainSheafOpenRestrictionIso, _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafCoboundary]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← _root_.OAI.AlgebraicTopology.Sheaf.OpenSheafification.TopCat.openRestrictionSheafificationIso_naturality_assoc,
    Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp,
    singularCochainPresheafOpenRestrictionIso_coboundary]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `X` 为拓扑空间。设 `U ⊆ X` 为开集，`R` 为交换环。记 `C_X` 和 `C_U` 分别为
`X` 和 `U` 上的 `R` 值奇异上链预层复形的逐次层化。
由开子空间上的上链的相应同构以及层化与开集限制的相容性，
可得同构 `C_X|_U ≅ C_U`。 -/
def singularCochainSheafComplexOpenRestrictionIso :
    ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex R X) ≅
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex R (TopCat.of U) :=
  HomologicalComplex.Hom.isoOfComponents (singularCochainSheafOpenRestrictionIso R X U)
    (by
      intro i j hij
      obtain rfl := hij
      simpa only [Functor.mapHomologicalComplex_obj_d, _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex_d] using
        (singularCochainSheafOpenRestrictionIso_coboundary R X U i).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 内蕴奇异上链层与环境空间的奇异上链层之间的比较满足单位态射的归一化条件。 -/
@[reassoc]
lemma toSheafify_singularCochainSheafOpenRestrictionIso (n : ℕ) :
    Functor.whiskerLeft U.isOpenEmbedding.functor.op
        (toSheafify (Opens.grothendieckTopology X) (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)) ≫
      (singularCochainSheafOpenRestrictionIso R X U n).hom.hom =
    (singularCochainPresheafOpenRestrictionIso R X U n).hom ≫
      toSheafify (Opens.grothendieckTopology (TopCat.of U))
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R (TopCat.of U) n) := by
  rw [← _root_.OAI.AlgebraicTopology.Sheaf.OpenSheafification.TopCat.toSheafify_openRestrictionSheafificationIso]
  dsimp only [singularCochainSheafOpenRestrictionIso]
  rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  simp only [Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]
  exact (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of U))
    (singularCochainPresheafOpenRestrictionIso R X U n).hom).symm

end
end

end

end OAI.AlgebraicTopology.Singular.SheafCochainOpenRestriction

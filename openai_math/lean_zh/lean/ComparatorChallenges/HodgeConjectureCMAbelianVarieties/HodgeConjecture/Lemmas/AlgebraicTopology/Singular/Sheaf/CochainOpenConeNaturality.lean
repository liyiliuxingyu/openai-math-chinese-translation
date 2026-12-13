/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.CochainOpenCone
import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.MappingConeMapNaturality

namespace OAI.AlgebraicTopology.Singular.CochainOpenConeNaturality

/-! # 局部限制映射之锥的自然性 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

section
section

variable (R : Type) [CommRing R] (X : TopCat.{0})
  {V W V' W' : Opens X} (i : W ⟶ V) (i' : W' ⟶ V') (a : V' ⟶ V) (b : W' ⟶ W)

/-- 设 `X` 为拓扑空间。设 `W ⊆ V`、`W′ ⊆ V′` 为开子集，且 `V′ ⊆ V`、`W′ ⊆ W`。
这个拓扑空间对的映射 `(V′,W′) → (V,W)` 由两个包含映射给出。 -/
def openInclusionPairMap : _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i' ⟶ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i :=
  TopPair.ofHom ((Opens.toTopCat X).map a) ((Opens.toTopCat X).map b) (by ext x; rfl)

/-- 沿开集包含映射所成方块限制未层化的上链。 -/
lemma openRawSingularRestriction_square :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X i ≫ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X b =
      _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X a ≫ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X i' := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map i.op ≫
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map b.op =
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map a.op ≫
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map i'.op
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- 沿同一方块限制层的截面。 -/
lemma openSingularSheafRestriction_square :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X i ≫ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X b =
      _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X a ≫ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X i' := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf R X n).obj.map i.op ≫
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf R X n).obj.map b.op =
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf R X n).obj.map a.op ≫
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf R X n).obj.map i'.op
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- 设 `X` 为拓扑空间。设 `W ⊆ V`、`W′ ⊆ V′` 为开子集，且 `V′ ⊆ V`、`W′ ⊆ W`。
给定交换环 `R`，奇异上链的限制诱导映射 `Cone(C^•(V;R) →
C^•(W;R)) → Cone(C^•(V′;R) → C^•(W′;R))`，这里将所有复形补零延拓到负次，
并视为阿贝尔群复形。 -/
def openRawSingularRestrictionConeMap :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionCone R X i ⟶ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionCone R X i' :=
  CochainComplex.mappingCone.map _ _
    (HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X a) ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X b) ComplexShape.embeddingUpNat)
    (by rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
      openRawSingularRestriction_square R X i i' a b])

/-- 设 `X` 为拓扑空间。设 `W ⊆ V`、`W′ ⊆ V′` 为开子集，且 `V′ ⊆ V`、`W′ ⊆ W`。
设 `C` 为以交换环
`R` 为系数的奇异上链层化后所得的复形。补零延拓到负次后，
截面的限制给出映射 `Cone(C(V) → C(W)) → Cone(C(V′) → C(W′))`。 -/
def openSingularSheafRestrictionConeMap :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionCone R X i ⟶ _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionCone R X i' :=
  CochainComplex.mappingCone.map _ _
    (HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X a) ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X b) ComplexShape.embeddingUpNat)
    (by rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
      openSingularSheafRestriction_square R X i i' a b])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 局部锥的层化映射关于环境开集具有自然性。 -/
@[reassoc]
lemma openRawToSingularSheafRestrictionCone_naturality :
    openRawSingularRestrictionConeMap R X i i' a b ≫
      _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawToSingularSheafRestrictionCone R X i' =
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawToSingularSheafRestrictionCone R X i ≫
      openSingularSheafRestrictionConeMap R X i i' a b := by
  dsimp only [openRawSingularRestrictionConeMap, openSingularSheafRestrictionConeMap,
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawToSingularSheafRestrictionCone]
  rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  congr 1 <;> rw [← HomologicalComplex.extendMap_comp,
    ← HomologicalComplex.extendMap_comp, _root_.OAI.AlgebraicTopology.Singular.SheafCochainTop.openSingularSheafRestriction_naturality]

/-- 开集上未层化的锥之间的同构恰为具有指定两个分量的
标准锥映射。 -/
lemma openRawSingularRestrictionConeIsoRelative_hom :
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeIsoRelative R X i).hom =
    CochainComplex.mappingCone.map _ _
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularCochainComplexIntIsoDual R X V).hom
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularCochainComplexIntIsoDual R X W).hom
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionInt_transport R X i) :=
  _root_.OAI.Algebra.Homology.MappingConeMapNaturality.CochainComplex.mappingCone.mapArrowHom_eq_map _ _ _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- 设 `R` 为交换环，`f : (X,A) → (Y,B)` 为拓扑空间对的映射。拉回
诱导阿贝尔群复形的映射 `Cone(C^•(Y;R) → C^•(B;R)) → Cone(C^•(X;R) →
C^•(A;R))`。取锥之前，先将奇异上链复形补零延拓到负次，
再遗忘其标量结构。 -/
def forgottenRelativeCochainConeMap {P Q : TopPair.{0}} (f : P ⟶ Q) :
    CochainComplex.mappingCone
        (((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).map
          (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R Q)) ⟶
      CochainComplex.mappingCone
        (((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).map
          (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R P)) :=
  CochainComplex.mappingCone.map _ _
    (((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).map
      (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeDualCochainShortComplexIntMap R f).τ₂)
    (((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).map
      (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeDualCochainShortComplexIntMap R f).τ₃)
    (by rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).map
          (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeDualCochainShortComplexIntMap R f).comm₂₃.symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- 开集上未层化的锥的比较映射保持开集对之间的映射。 -/
@[reassoc]
lemma openRawSingularRestrictionConeIsoRelative_naturality :
    openRawSingularRestrictionConeMap R X i i' a b ≫
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeIsoRelative R X i').hom =
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeIsoRelative R X i).hom ≫
      forgottenRelativeCochainConeMap R (openInclusionPairMap X i i' a b) := by
  rw [openRawSingularRestrictionConeIsoRelative_hom,
    openRawSingularRestrictionConeIsoRelative_hom]
  dsimp only [openRawSingularRestrictionConeMap, forgottenRelativeCochainConeMap]
  rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  congr 1
  · exact _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionInt_transport R X a
  · exact _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionInt_transport R X b

/-- 将未层化的局部锥与遗忘标量后的相对锥等同，
其中包括遗忘标量的典范比较。 -/
def openRawSingularRestrictionConeIsoForgottenRelative :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionCone R X i ≅
      ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).obj
        (CochainComplex.mappingCone (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i))) :=
  _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeIsoRelative R X i ≪≫
    (CochainComplex.mappingCone.mapHomologicalComplexIso
      (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i))
      (forget₂ (ModuleCat R) AddCommGrpCat)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 链层面上开集的未层化锥的完整比较映射的自然性。 -/
@[reassoc]
lemma openRawSingularRestrictionConeIsoForgottenRelative_naturality :
    openRawSingularRestrictionConeMap R X i i' a b ≫
      (openRawSingularRestrictionConeIsoForgottenRelative R X i').hom =
    (openRawSingularRestrictionConeIsoForgottenRelative R X i).hom ≫
      ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).map
        (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeCochainConeMap R (openInclusionPairMap X i i' a b)) := by
  dsimp only [openRawSingularRestrictionConeIsoForgottenRelative, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, openRawSingularRestrictionConeIsoRelative_naturality, Category.assoc,
    Category.assoc]
  apply (cancel_mono (CochainComplex.mappingCone.mapHomologicalComplexIso
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i'))
    (forget₂ (ModuleCat R) AddCommGrpCat)).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  dsimp only [_root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeCochainConeMap]
  rw [_root_.OAI.Algebra.Homology.MappingConeMapNaturality.CochainComplex.mappingCone.mapHomologicalComplexIso_naturality,
    Iso.inv_hom_id_assoc]
  rfl

/-- 设 `W ⊆ V` 为拓扑空间 `X` 的开子集，`R` 为交换环。这里
将未层化的上链从 `V` 到 `W` 的限制映射之锥的 `n` 次上同调与
在 `R` 模范畴中构造的 `H^n(Cone(C^•(V;R) → C^•(W;R)))` 的底加法群等同。为此，
将开子空间上链的相应同构与遗忘标量同取上同调
可交换这一事实结合起来。 -/
def openRawSingularRestrictionConeHomologyIso (n : ℤ) :
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionCone R X i).homology n ≅
      (forget₂ (ModuleCat R) AddCommGrpCat).obj
        ((CochainComplex.mappingCone
          (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i))).homology n) :=
  HomologicalComplex.homologyMapIso
    (openRawSingularRestrictionConeIsoForgottenRelative R X i) n ≪≫
      ShortComplex.mapHomologyIso
        ((CochainComplex.mappingCone
          (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i))).sc n)
        (forget₂ (ModuleCat R) AddCommGrpCat)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 未层化的锥的完整同调比较映射保持限制映射。 -/
@[reassoc]
lemma openRawSingularRestrictionConeHomologyIso_naturality (n : ℤ) :
    HomologicalComplex.homologyMap (openRawSingularRestrictionConeMap R X i i' a b) n ≫
      (openRawSingularRestrictionConeHomologyIso R X i' n).hom =
    (openRawSingularRestrictionConeHomologyIso R X i n).hom ≫
      (forget₂ (ModuleCat R) AddCommGrpCat).map
        (HomologicalComplex.homologyMap
          (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeCochainConeMap R (openInclusionPairMap X i i' a b)) n) := by
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat ℤᵘᵖ n
  change H.map (openRawSingularRestrictionConeMap R X i i' a b) ≫
      (H.map (openRawSingularRestrictionConeIsoForgottenRelative R X i').hom ≫ _) =
    (H.map (openRawSingularRestrictionConeIsoForgottenRelative R X i).hom ≫ _) ≫ _
  rw [← Category.assoc, ← H.map_comp,
    openRawSingularRestrictionConeIsoForgottenRelative_naturality, H.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (fun f => H.map
    (openRawSingularRestrictionConeIsoForgottenRelative R X i).hom ≫ f)
    (ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat R) ℤᵘᵖ n).map
        (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeCochainConeMap R (openInclusionPairMap X i i' a b)))
      (forget₂ (ModuleCat R) AddCommGrpCat))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 开集上锥的等价经由这个典范同调比较映射和自然的
相对求值配对分解。 -/
lemma openRawSingularRestrictionConeCohomologyEquivRelative_eq (n : ℕ)
    (z : (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionCone R X i).homology ((n : ℤ) - 1)) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeCohomologyEquivRelative R X i n z =
      _root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeCochainConeCohomologyEquivCanonical R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i) n
        ((openRawSingularRestrictionConeHomologyIso R X i ((n : ℤ) - 1)).hom z) := by
  let eA := _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeIsoRelative R X i
  let eB := CochainComplex.mappingCone.mapHomologicalComplexIso
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i))
    (forget₂ (ModuleCat R) AddCommGrpCat)
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat ℤᵘᵖ ((n : ℤ) - 1)
  change _root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeCochainConeCohomologyEquivCanonical R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i) n
    ((ShortComplex.mapHomologyIso _ (forget₂ (ModuleCat R) AddCommGrpCat)).hom
      (H.map eB.inv (H.map eA.hom z))) =
    _root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeCochainConeCohomologyEquivCanonical R (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openInclusionPair X i) n
      ((ShortComplex.mapHomologyIso _ (forget₂ (ModuleCat R) AddCommGrpCat)).hom
        (H.map (eA.hom ≫ eB.inv) z))
  rw [H.map_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 未层化的局部锥的比较映射关于相对上同调的精确自然性，
其中包括分次及遗忘标量所涉及的全部同构。 -/
lemma openRawSingularRestrictionConeCohomologyEquivRelative_naturality (n : ℕ)
    (z : (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionCone R X i).homology ((n : ℤ) - 1)) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeCohomologyEquivRelative R X i' n
        (HomologicalComplex.homologyMap (openRawSingularRestrictionConeMap R X i i' a b)
          ((n : ℤ) - 1) z) =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n (openInclusionPairMap X i i' a b)
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeCohomologyEquivRelative R X i n z) := by
  rw [openRawSingularRestrictionConeCohomologyEquivRelative_eq,
    openRawSingularRestrictionConeCohomologyEquivRelative_eq]
  have h := ConcreteCategory.congr_hom
    (openRawSingularRestrictionConeHomologyIso_naturality R X i i' a b ((n : ℤ) - 1)) z
  change (openRawSingularRestrictionConeHomologyIso R X i' ((n : ℤ) - 1)).hom
      (HomologicalComplex.homologyMap (openRawSingularRestrictionConeMap R X i i' a b)
        ((n : ℤ) - 1) z) =
    HomologicalComplex.homologyMap (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeCochainConeMap R (openInclusionPairMap X i i' a b))
      ((n : ℤ) - 1) ((openRawSingularRestrictionConeHomologyIso R X i ((n : ℤ) - 1)).hom z) at h
  rw [h]
  exact _root_.OAI.AlgebraicTopology.Singular.RelativeCochainIntMap.relativeCochainConeCohomologyEquivCanonical_naturality _ _ _ _

/-- 设 `W ⊆ V` 为拓扑空间 `X` 中的开子集，二者均为仿紧 Hausdorff 空间。记
`C` 为有理系数奇异上链复形的层化。层化在每个整数次数上诱导同构
`H^n(Cone(C^•(V;ℚ) → C^•(W;ℚ))) ≅ H^n(Cone(C(V) → C(W)))`，
由此将未层化的上链与上链层的截面进行比较。 -/
def openRawToSingularSheafRestrictionConeHomologyIso
    [ParacompactSpace V] [T2Space V] [ParacompactSpace W] [T2Space W] (n : ℤ) :
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionCone ℚ X i).homology n ≅
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionCone ℚ X i).homology n :=
  letI := _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawToSingularSheafRestrictionCone_quasiIso X i
  asIso (HomologicalComplex.homologyMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawToSingularSheafRestrictionCone ℚ X i) n)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 对层化拟同构取逆后，局部限制映射所成的方块
仍然交换。 -/
@[reassoc]
lemma openRawToSingularSheafRestrictionConeHomologyIso_inv_naturality
    [ParacompactSpace V] [T2Space V] [ParacompactSpace W] [T2Space W]
    [ParacompactSpace V'] [T2Space V'] [ParacompactSpace W'] [T2Space W'] (n : ℤ) :
    HomologicalComplex.homologyMap (openSingularSheafRestrictionConeMap ℚ X i i' a b) n ≫
      (openRawToSingularSheafRestrictionConeHomologyIso X i' n).inv =
    (openRawToSingularSheafRestrictionConeHomologyIso X i n).inv ≫
      HomologicalComplex.homologyMap (openRawSingularRestrictionConeMap ℚ X i i' a b) n := by
  have h := congrArg (HomologicalComplex.homologyFunctor AddCommGrpCat ℤᵘᵖ n).map
    (openRawToSingularSheafRestrictionCone_naturality ℚ X i i' a b)
  rw [Functor.map_comp, Functor.map_comp] at h
  change HomologicalComplex.homologyMap (openRawSingularRestrictionConeMap ℚ X i i' a b) n ≫
      (openRawToSingularSheafRestrictionConeHomologyIso X i' n).hom =
    (openRawToSingularSheafRestrictionConeHomologyIso X i n).hom ≫
      HomologicalComplex.homologyMap (openSingularSheafRestrictionConeMap ℚ X i i' a b) n at h
  apply (cancel_mono (openRawToSingularSheafRestrictionConeHomologyIso X i' n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h, Iso.inv_hom_id_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 局部层截面之锥的完整比较映射使环境开集上的限制映射
与相对上同调的拉回相对应。 -/
lemma openSingularSheafRestrictionConeCohomologyEquivRelative_naturality
    [ParacompactSpace V] [T2Space V] [ParacompactSpace W] [T2Space W]
    [ParacompactSpace V'] [T2Space V'] [ParacompactSpace W'] [T2Space W'] (n : ℕ)
    (z : (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionCone ℚ X i).homology ((n : ℤ) - 1)) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionConeCohomologyEquivRelative X i' n
        (HomologicalComplex.homologyMap (openSingularSheafRestrictionConeMap ℚ X i i' a b)
          ((n : ℤ) - 1) z) =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n (openInclusionPairMap X i i' a b)
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openSingularSheafRestrictionConeCohomologyEquivRelative X i n z) := by
  change _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeCohomologyEquivRelative ℚ X i' n
      ((openRawToSingularSheafRestrictionConeHomologyIso X i' ((n : ℤ) - 1)).inv
        (HomologicalComplex.homologyMap (openSingularSheafRestrictionConeMap ℚ X i i' a b)
          ((n : ℤ) - 1) z)) =
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n (openInclusionPairMap X i i' a b)
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenCone.openRawSingularRestrictionConeCohomologyEquivRelative ℚ X i n
        ((openRawToSingularSheafRestrictionConeHomologyIso X i ((n : ℤ) - 1)).inv z))
  have h := ConcreteCategory.congr_hom
    (openRawToSingularSheafRestrictionConeHomologyIso_inv_naturality X i i' a b
      ((n : ℤ) - 1)) z
  change (openRawToSingularSheafRestrictionConeHomologyIso X i' ((n : ℤ) - 1)).inv
      (HomologicalComplex.homologyMap (openSingularSheafRestrictionConeMap ℚ X i i' a b)
        ((n : ℤ) - 1) z) =
    HomologicalComplex.homologyMap (openRawSingularRestrictionConeMap ℚ X i i' a b)
      ((n : ℤ) - 1) ((openRawToSingularSheafRestrictionConeHomologyIso X i ((n : ℤ) - 1)).inv z) at h
  rw [h]
  exact openRawSingularRestrictionConeCohomologyEquivRelative_naturality _ _ _ _ _ _ _ _

end
end

end

end OAI.AlgebraicTopology.Singular.CochainOpenConeNaturality

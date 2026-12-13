/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainOpenSections
import HodgeConjecture.Lemmas.Algebra.Homology.MappingConeQuasiIso
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeCochainCone
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeCochainConeNaturality
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportSingularGlobal
import HodgeConjecture.Lemmas.Algebra.Homology.MapExtendNaturality

namespace OAI.AlgebraicTopology.Singular.SheafCochainOpenCone

/-! # 局部奇异上链限制映射的锥

比较映射是由层化单位态射与限制映射诱导的
锥映射。锥的 `n - 1` 次上同调给出 `n` 次相对上同调。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

section
section

variable (R : Type) [CommRing R] (X : TopCat.{0})

local instance singularCochainOpenConeDerivedCategory : HasDerivedCategory AddCommGrpCat :=
  HasDerivedCategory.standard AddCommGrpCat

/-- 设 `R` 为交换环，`W ⊆ V` 为拓扑空间 `X` 中的开子集。这里给出
奇异上链限制映射 `C^*(V; R) → C^*(W; R)` 的映射锥。取锥之前，两个上链复形均
通过补零延拓到负整数次数，而锥本身在
`-1` 次可以有非零项。 -/
def openRawSingularRestrictionCone {V W : Opens X} (i : W ⟶ V) :
    CochainComplex AddCommGrpCat ℤ :=
  CochainComplex.mappingCone
    (HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X i)
      ComplexShape.embeddingUpNat)

/-- 设 `R` 为交换环，`W ⊆ V` 为拓扑空间 `X` 中的开子集。设 `S^•` 为
`X` 上奇异上链的层化。这里的 `Cone(Γ(V, S^•) → Γ(W, S^•))` 是在
两个截面复形都补零延拓到负整数次数之后构造的。 -/
def openSingularSheafRestrictionCone {V W : Opens X} (i : W ⟶ V) :
    CochainComplex AddCommGrpCat ℤ :=
  CochainComplex.mappingCone
    (HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X i)
      ComplexShape.embeddingUpNat)

/-- 补零延拓后的局部层化与限制映射所成的交换方块。 -/
lemma openSingularSheafRestrictionInt_naturality {V W : Opens X} (i : W ⟶ V) :
    HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X i)
        ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawToSingularCochainSheafComplex R X W)
        ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawToSingularCochainSheafComplex R X V)
        ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openSingularSheafRestriction R X i)
        ComplexShape.embeddingUpNat := by
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainTop.openSingularSheafRestriction_naturality]

/-- 设 `R` 为交换环，`W ⊆ V` 为拓扑空间 `X` 中的开子集。将
`V` 和 `W` 上的奇异上链映到层化后相应截面的映射与限制映射可交换。
这里给出由此诱导的从 `Cone(C^*(V; R) → C^*(W; R))` 到这些
层截面的限制映射之锥的映射，各复形均以整数为指标。 -/
def openRawToSingularSheafRestrictionCone {V W : Opens X} (i : W ⟶ V) :
    openRawSingularRestrictionCone R X i ⟶ openSingularSheafRestrictionCone R X i :=
  CochainComplex.mappingCone.map _ _
    (HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawToSingularCochainSheafComplex R X V)
      ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawToSingularCochainSheafComplex R X W)
      ComplexShape.embeddingUpNat)
    (openSingularSheafRestrictionInt_naturality R X i)

/-- 只要这两个局部开子空间都是仿紧 Hausdorff 空间，
锥的比较映射就是拟同构。 -/
theorem openRawToSingularSheafRestrictionCone_quasiIso {V W : Opens X} (i : W ⟶ V)
    [ParacompactSpace V] [T2Space V] [ParacompactSpace W] [T2Space W] :
    QuasiIso (openRawToSingularSheafRestrictionCone ℚ X i) := by
  let := _root_.OAI.AlgebraicTopology.Singular.SheafCochainTop.openRawToSingularCochainSheafComplex_quasiIso X V
  let := _root_.OAI.AlgebraicTopology.Singular.SheafCochainTop.openRawToSingularCochainSheafComplex_quasiIso X W
  exact _root_.OAI.Algebra.Homology.MappingConeQuasiIso.CochainComplex.mappingCone.map_quasiIso_of_vertical_quasiIso _ _ _ _ _

/-- 设 `W ⊆ V` 为拓扑空间 `X` 中的开子集。这里的拓扑空间对 `(V, W)`
由这两个子空间及其包含映射组成。 -/
def openInclusionPair {V W : Opens X} (i : W ⟶ V) : TopPair :=
  TopPair.of ((Opens.toTopCat X).map i)
    (Topology.IsEmbedding.of_comp ((Opens.toTopCat X).map i).hom.continuous
      V.inclusion'.hom.continuous W.isOpenEmbedding.isEmbedding)

set_option backward.isDefEq.respectTransparency false in
/-- 设 `R` 为交换环，`V` 为拓扑空间 `X` 的开子集。这里将奇异上链预层复形
在 `V` 处的取值与 `Hom_R(C_*(V; R), R)` 等同，
后者视为阿贝尔群复形。 -/
def openRawSingularCochainComplexIsoDual (V : Opens X) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularCochainComplex R X V ≅
      ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
        (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex (_root_.OAI.AlgebraicTopology.Singular.Cohomology.SingularChainComplex R (TopCat.of V))) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (AddEquiv.refl (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X (.op V) n)).toAddCommGrpIso) (by
      intro n m h
      obtain rfl := h
      dsimp only [_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularCochainComplex]
      rw [Functor.mapHomologicalComplex_obj_d,
        Functor.mapHomologicalComplex_obj_d,
        _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex_d,
        _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex_d]
      ext φ
      rfl)

/-- 上述等同保持由开集之间的包含映射诱导的
奇异链包含映射的对偶。 -/
lemma openRawSingularRestriction_transport {V W : Opens X} (i : W ⟶ V) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X i ≫ (openRawSingularCochainComplexIsoDual R X W).hom =
      (openRawSingularCochainComplexIsoDual R X V).hom ≫
        ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).map
          (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap
            ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj (openInclusionPair X i)).hom) := rfl

/-- 设 `R` 为交换环，`V` 为拓扑空间 `X` 的开子集。忘却模结构后，
这里将 `V` 上奇异上链复形向整数次的延拓与其奇异链复形
延拓到整数次后所得的线性对偶等同。 -/
def openRawSingularCochainComplexIntIsoDual (V : Opens X) :
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularCochainComplex R X V).extend ComplexShape.embeddingUpNat ≅
      ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).obj
        ((_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex (_root_.OAI.AlgebraicTopology.Singular.Cohomology.SingularChainComplex R (TopCat.of V))).extend
          ComplexShape.embeddingUpNat) :=
  (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
    (openRawSingularCochainComplexIsoDual R X V) ≪≫
      (_root_.OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (forget₂ (ModuleCat R) AddCommGrpCat)
        (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex (_root_.OAI.AlgebraicTopology.Singular.Cohomology.SingularChainComplex R (TopCat.of V)))
        ComplexShape.embeddingUpNat).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- 整数次情形的比较保持原空间对的限制映射。 -/
lemma openRawSingularRestrictionInt_transport {V W : Opens X} (i : W ⟶ V) :
    HomologicalComplex.extendMap (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X i)
        ComplexShape.embeddingUpNat ≫
      (openRawSingularCochainComplexIntIsoDual R X W).hom =
    (openRawSingularCochainComplexIntIsoDual R X V).hom ≫
      ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).map
        (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (openInclusionPair X i)) := by
  dsimp only [openRawSingularCochainComplexIntIsoDual, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom]
  change (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).map
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochainOpenSections.openRawSingularRestriction R X i) ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, openRawSingularRestriction_transport,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg
    (fun f => HomologicalComplex.extendMap
      (openRawSingularCochainComplexIsoDual R X V).hom ComplexShape.embeddingUpNat ≫ f)
    (_root_.OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex.mapExtendCanonicalIso_inv_naturality
      (forget₂ (ModuleCat R) AddCommGrpCat)
      (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj (openInclusionPair X i)).hom)
      ComplexShape.embeddingUpNat)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `R` 为交换环，`W ⊆ V` 为拓扑空间 `X` 的开子集。
忘却 `R`-模结构后，这里将奇异上链预层的限制映射所成的映射锥
与空间对 `(V, W)` 的链映射的对偶所成的映射锥等同。
两个映射锥均采用整数分次。 -/
def openRawSingularRestrictionConeIsoRelative {V W : Opens X} (i : W ⟶ V) :
    openRawSingularRestrictionCone R X i ≅
      CochainComplex.mappingCone
        (((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex ℤᵘᵖ).map
          (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (openInclusionPair X i))) :=
  HomologicalComplex.homotopyCofiber.mapArrowIso _ _
    (fun j => ⟨j - 1, ComplexShape.up_mk _ _ (by lia)⟩)
    (Arrow.isoMk (openRawSingularCochainComplexIntIsoDual R X V)
      (openRawSingularCochainComplexIntIsoDual R X W)
      (openRawSingularRestrictionInt_transport R X i).symm)

/-- 设 `R` 为交换环，`W ⊆ V` 为拓扑空间 `X` 的开子集。此加法同构为
`H^{n-1}(Cone(C^*(V; R) → C^*(W; R))) ≃ H^n(V, W; R)`，其中右侧为
相对奇异上同调，映射锥采用整数分次。 -/
def openRawSingularRestrictionConeCohomologyEquivRelative {V W : Opens X}
    (i : W ⟶ V) (n : ℕ) :
    (openRawSingularRestrictionCone R X i).homology ((n : ℤ) - 1) ≃+
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R (openInclusionPair X i) n :=
  (HomologicalComplex.homologyMapIso
    (openRawSingularRestrictionConeIsoRelative R X i) ((n : ℤ) - 1)).addCommGroupIsoToAddEquiv
    |>.trans <|
  (HomologicalComplex.homologyMapIso
    (CochainComplex.mappingCone.mapHomologicalComplexIso
      (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (openInclusionPair X i))
      (forget₂ (ModuleCat R) AddCommGrpCat)).symm ((n : ℤ) - 1)).addCommGroupIsoToAddEquiv
    |>.trans <|
  (ShortComplex.mapHomologyIso
    ((CochainComplex.mappingCone
      (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R (openInclusionPair X i))).sc ((n : ℤ) - 1))
    (forget₂ (ModuleCat R) AddCommGrpCat)).addCommGroupIsoToAddEquiv
    |>.trans (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeCochainConeCohomologyEquivCanonical R (openInclusionPair X i) n).toAddEquiv

/-- 设 `W ⊆ V` 为拓扑空间 `X` 的开子集，且这两个子空间均为仿紧
Hausdorff 空间。设 `S^•` 为 `X` 上有理系数奇异上链复形的层化。
此加法同构将 `H^{n-1}(Cone(Γ(V, S^•) → Γ(W, S^•)))` 与相对奇异上同调
`H^n(V, W; ℚ)` 等同。 -/
def openSingularSheafRestrictionConeCohomologyEquivRelative {V W : Opens X}
    (i : W ⟶ V) [ParacompactSpace V] [T2Space V]
    [ParacompactSpace W] [T2Space W] (n : ℕ) :
    (openSingularSheafRestrictionCone ℚ X i).homology ((n : ℤ) - 1) ≃+
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (openInclusionPair X i) n :=
  letI := openRawToSingularSheafRestrictionCone_quasiIso X i
  (asIso (HomologicalComplex.homologyMap
    (openRawToSingularSheafRestrictionCone ℚ X i) ((n : ℤ) - 1))).symm.addCommGroupIsoToAddEquiv
    |>.trans (openRawSingularRestrictionConeCohomologyEquivRelative ℚ X i n)

end
end

end

end OAI.AlgebraicTopology.Singular.SheafCochainOpenCone

/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

namespace OAI.AlgebraicTopology.Singular.HomologyZeroNaturality

open _root_.SSet
open _root_.TopCat

/-!
# 零次同调增广映射的自然性

增广映射关于单纯映射和连续映射均具有自然性。因此，
道路连通空间之间的连续映射在零次同调上诱导同构。
若源空间非空且目标空间道路连通，则诱导映射为满态射。

增广映射的证明是将以下文件中以加法群为值的情形的证明
[`SphereSixComplex/Topology/StandardSimplexSimplicialSingularComparisonGeneral.lean`](https://github.com/deancureton/sphere-six-complex/blob/895c0a0/SphereSixComplex/Topology/StandardSimplexSimplicialSingularComparisonGeneral.lean)
推广到任意系数对象。
-/

noncomputable section

universe w v u

open _root_.CategoryTheory Limits _root_.AlgebraicTopology _root_.HomologicalComplex
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

namespace SSet
open _root_.SSet

/-- 在非负次链复形中，零次链就是零次循环。 -/
def chainComplexXZeroIsoCyclesZero (K : ChainComplex C ℕ) : K.X 0 ≅ K.cycles 0 where
  hom := K.liftCycles (𝟙 _) 0 (by simp) (by simp)
  inv := K.iCycles 0
  hom_inv_id := by simp
  inv_hom_id := by
    rw [← cancel_mono (K.iCycles 0)]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- 任意系数对象的增广映射的自然性。 -/
@[reassoc]
theorem homology₀ε_naturality {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  let K := X.chainComplex R
  let L := Y.chainComplex R
  let φ := SSet.chainComplexMap f R
  let e₀ := chainComplexXZeroIsoCyclesZero K
  apply (cancel_epi (K.homologyπ 0)).1
  apply (cancel_epi e₀.hom).1
  apply X.chainComplex_hom_ext
  intro x
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  change X.ιChainComplex x ≫ K.liftCycles (𝟙 _) 0 (by simp) (by simp) ≫
      HomologicalComplex.cyclesMap φ 0 ≫ L.homologyπ 0 ≫ Y.homology₀ε R =
    X.ιChainComplex x ≫ K.liftCycles (𝟙 _) 0 (by simp) (by simp) ≫
      K.homologyπ 0 ≫ X.homology₀ε R
  simp only [← Category.assoc, HomologicalComplex.comp_liftCycles, Category.comp_id,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  simp only [Category.assoc]
  have hlift : L.liftCycles
      (X.ιChainComplex x ≫ (SSet.chainComplexMap f R).f 0) 0 (by simp) (by simp) =
      L.liftCycles (Y.ιChainComplex (f.app _ x)) 0 (by simp) (by simp) := by
    apply (cancel_mono (L.iCycles 0)).1
    simpa only [HomologicalComplex.liftCycles_i] using
      SSet.ι_chainComplexMap_f X Y f R x
  rw [hlift]
  exact (Y.liftCycles_ιChainComplex_homologyπ_homology₀ε R (f.app _ x)).trans
    (X.liftCycles_ιChainComplex_homologyπ_homology₀ε R x).symm

/-- 一个顶点给出零次增广映射的一个截面。 -/
theorem homology₀ε_epi_of_vertex (X : SSet.{w}) (R : C) (x : X _⦋0⦌) :
    Epi (X.homology₀ε R) := by
  apply epi_of_epi_fac (f :=
    (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
      (X.chainComplex R).homologyπ 0) (h := 𝟙 R)
  simpa only [Category.assoc] using
    X.liftCycles_ιChainComplex_homologyπ_homology₀ε R x

end SSet

namespace TopCat
open _root_.TopCat

/-- 零次奇异同调增广映射的自然性。 -/
@[reassoc]
theorem singularHomology₀ε_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (R : C) :
    ((singularHomologyFunctor C 0).obj R).map f ≫ Y.singularHomology₀ε R =
      X.singularHomology₀ε R :=
  _root_.OAI.AlgebraicTopology.Singular.HomologyZeroNaturality.SSet.homology₀ε_naturality (toSSet.map f) R

/-- 非空空间的零次增广映射为满射。 -/
theorem singularHomology₀ε_epi (X : TopCat.{w}) [Nonempty X] (R : C) :
    Epi (X.singularHomology₀ε R) :=
  _root_.OAI.AlgebraicTopology.Singular.HomologyZeroNaturality.SSet.homology₀ε_epi_of_vertex (toSSet.obj X) R
    ((X.toSSetObjEquiv _).symm (ContinuousMap.const _ (Classical.arbitrary X)))

/-- 到道路连通空间的任意映射在零次同调上都诱导满射，
只要源空间非空。 -/
theorem singularHomologyMap_zero_epi {X Y : TopCat.{w}} [Nonempty X]
    [PathConnectedSpace Y] (f : X ⟶ Y) (R : C) :
    Epi (((singularHomologyFunctor C 0).obj R).map f) := by
  let : Epi (X.singularHomology₀ε R) := (singularHomology₀ε_epi X) R
  have : Epi (((singularHomologyFunctor C 0).obj R).map f ≫
      Y.singularHomology₀ε R) := by
    rw [singularHomology₀ε_naturality]
    infer_instance
  exact (epi_comp_iff_of_isIso _ (Y.singularHomology₀ε R)).mp this

/-- 道路连通空间之间的映射在零次同调上诱导同构。 -/
theorem singularHomologyMap_zero_isIso {X Y : TopCat.{w}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) (R : C) :
    IsIso (((singularHomologyFunctor C 0).obj R).map f) := by
  have : IsIso (((singularHomologyFunctor C 0).obj R).map f ≫
      Y.singularHomology₀ε R) := by
    rw [singularHomology₀ε_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Y.singularHomology₀ε R)

end TopCat

end

end OAI.AlgebraicTopology.Singular.HomologyZeroNaturality

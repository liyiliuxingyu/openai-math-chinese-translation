/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.Algebra.Homology.LinearDual
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso

namespace OAI.AlgebraicTopology.Singular.Contractible

open _root_.AlgebraicTopology

/-!
# 可缩空间的奇异链

拓扑空间的同伦等价诱导奇异链复形的同伦等价。
因此，可缩空间的奇异链复形在所有正次数上都正合，
而由于链同伦等价可以对偶化，其奇异*上链*
复形在所有正次数上也正合。层论比较真正需要的是上链复形的结论。
由同伦等价推出这一结论，使它对任意交换环都成立。
仅凭链复形的正合性并不足够，因为环上的对偶化通常不保持
正合性。

与单点空间的比较用到了 Mathlib 对全不连通空间所做的
显式计算。
-/

noncomputable section

open _root_.CategoryTheory
open scoped ContinuousMap

universe u

section

variable (R : Type u) [CommRing R]

/-- 拓扑空间的同伦等价诱导奇异链复形的
同伦等价。 -/
def singularChainHomotopyEquivOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    HomotopyEquiv
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of X))
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of Y)) :=
  let F := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  have hX : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) :=
    Classical.choice e.left_inv
  have hY : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of Y)) :=
    Classical.choice e.right_inv
  { hom := F.map f
    inv := F.map g
    homotopyHomInvId := (Homotopy.ofEq (F.map_comp f g).symm).trans
      ((hX.singularChainComplexFunctorObjMap (ModuleCat.of R R)).trans
        (Homotopy.ofEq (F.map_id (TopCat.of X))))
    homotopyInvHomId := (Homotopy.ofEq (F.map_comp g f).symm).trans
      ((hY.singularChainComplexFunctorObjMap (ModuleCat.of R R)).trans
        (Homotopy.ofEq (F.map_id (TopCat.of Y)))) }

/-- 可缩空间的奇异链复形与单点空间的奇异链复形
同伦等价。 -/
def contractibleSingularChainHomotopyEquiv
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    HomotopyEquiv
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of X))
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of (ULift.{u} Unit))) :=
  let e : X ≃ₕ ULift.{u} Unit :=
    (Classical.choice (ContractibleSpace.hequiv_unit X)).trans
      (Homeomorph.ulift.{u, 0}.symm.toHomotopyEquiv)
  singularChainHomotopyEquivOfHomotopyEquiv R e

/-- 可缩空间的奇异链复形在正次数上正合。 -/
lemma singularChainComplex_exactAt_of_contractible
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) :
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      (TopCat.of X)).ExactAt n := by
  let e := contractibleSingularChainHomotopyEquiv R X
  rw [exactAt_iff_of_quasiIsoAt e.hom n]
  exact singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace
    (ModuleCat.{u} R) n (ModuleCat.of R R) (TopCat.of (ULift.{u} Unit)) hn

/-- 可缩空间的奇异上链复形在正次数上正合。 -/
lemma singularCochainComplex_exactAt_of_contractible
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) :
    HomologicalComplex.ExactAt
      ((_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of X)))) (n + 1) := by
  -- `C_*(X)` 与将系数置于零次所得的复形链同伦等价。
  let e := _root_.OAI.Algebra.Homology.LinearDualHomotopy.HomologicalComplex.linearDualHomotopyEquiv
    ((contractibleSingularChainHomotopyEquiv R X).trans <|
      (HomotopyEquiv.ofIso (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
        (ModuleCat.{u} R) (ModuleCat.of R R) (TopCat.of (ULift.{u} Unit)))).trans
        (ChainComplex.alternatingConstHomotopyEquiv _))
  rw [← exactAt_iff_of_quasiIsoAt e.hom (n + 1)]
  refine HomologicalComplex.ExactAt.of_isZero ?_
  have h := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
    (∐ fun _ : TopCat.of (ULift.{u} Unit) => ModuleCat.of R R) (n + 1) (by simp)
  have : Subsingleton
      (((ChainComplex.single₀ (ModuleCat.{u} R)).obj
        (∐ fun _ : TopCat.of (ULift.{u} Unit) => ModuleCat.of R R)).X (n + 1)) :=
    ModuleCat.subsingleton_of_isZero h
  exact ModuleCat.isZero_of_subsingleton (M := ModuleCat.of R (Module.Dual R _))

/-- 以像等于核的形式表述可缩空间的奇异上链复形的
正合性。 -/
lemma singularChain_dual_range_eq_ker_of_contractible
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) :
    LinearMap.range
        ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (TopCat.of X)).d (n + 1) n).hom.dualMap =
      LinearMap.ker
        ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (TopCat.of X)).d (n + 2) (n + 1)).hom.dualMap := by
  have h := singularCochainComplex_exactAt_of_contractible R X n
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)] at h
  exact h.moduleCat_range_eq_ker

end

end

end OAI.AlgebraicTopology.Singular.Contractible

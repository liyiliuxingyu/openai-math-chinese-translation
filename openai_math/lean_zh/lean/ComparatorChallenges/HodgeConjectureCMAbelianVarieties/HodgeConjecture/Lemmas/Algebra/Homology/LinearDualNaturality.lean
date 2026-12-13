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

namespace OAI.Algebra.Homology.LinearDualNaturality

open _root_.CategoryTheory
open _root_.CategoryTheory.ShortComplex
open _root_.HomologicalComplex

/-!
# 同调上线性对偶的自然性

具体的循环代表元与典范的泛系数等价均与短复形的态射
相容。利用这些恒等式，可就上同调变量将
几何上的盖积恒等式下降到上同调类。

在高一层的复形上也有相同结论。泛系数等价
`HomologicalComplex.linearDualHomologyEquiv` 将线性对偶上链复形的上同调
与同调的对偶相等同，并使对偶化所得的上链映射与同调映射的
对偶相对应。
-/

noncomputable section

open _root_.CategoryTheory

universe u

namespace CategoryTheory
open _root_.CategoryTheory
namespace ShortComplex
open _root_.CategoryTheory
open _root_.CategoryTheory.ShortComplex

section CommRing
variable {R : Type u} [CommRing R]

/-- 模的短复形中一个显式给定的循环的典范同调类。 -/
def moduleCatHomologyClass (S : ShortComplex (ModuleCat.{u} R)) :
    LinearMap.ker S.g.hom →ₗ[R] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp (LinearMap.range S.moduleCatToCycles).mkQ

/-- 每个同调类都有具体的循环代表元。 -/
lemma moduleCatHomologyClass_surjective (S : ShortComplex (ModuleCat.{u} R)) :
    Function.Surjective (moduleCatHomologyClass S) :=
  S.moduleCatHomologyIso.toLinearEquiv.symm.surjective.comp
    (Submodule.mkQ_surjective _)

set_option backward.isDefEq.respectTransparency false in
/-- 短复形的态射将循环映为循环。 -/
def moduleCatCycleMap {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T) :
    LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom :=
  f.τ₂.hom.restrict (fun x hx ↦ by
    change T.g.hom (f.τ₂.hom x) = 0
    have h := ConcreteCategory.congr_hom f.comm₂₃ x
    change T.g.hom (f.τ₂.hom x) = f.τ₃.hom (S.g.hom x) at h
    rwa [show S.g.hom x = 0 from hx, map_zero] at h)

set_option backward.isDefEq.respectTransparency false in
lemma moduleCatCyclesIso_inv_cycleMap {S T : ShortComplex (ModuleCat.{u} R)}
    (f : S ⟶ T) :
    S.moduleCatCyclesIso.inv ≫ cyclesMap f =
      ModuleCat.ofHom (moduleCatCycleMap f) ≫ T.moduleCatCyclesIso.inv := by
  rw [← cancel_mono T.iCycles]
  simp only [Category.assoc, _root_.CategoryTheory.ShortComplex.cyclesMap_i, moduleCatCyclesIso_inv_iCycles_assoc,
    moduleCatCyclesIso_inv_iCycles]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- 取循环的同调类与施加诱导的同调映射相交换。 -/
lemma moduleCatHomologyClass_naturality {S T : ShortComplex (ModuleCat.{u} R)}
    (f : S ⟶ T) (x : LinearMap.ker S.g.hom) :
    (homologyMap f).hom ((moduleCatHomologyClass S) x) =
      (moduleCatHomologyClass T) (moduleCatCycleMap f x) := by
  have h :
      S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ homologyMap f =
        ModuleCat.ofHom (moduleCatCycleMap f) ≫ T.moduleCatCyclesIso.inv ≫ T.homologyπ := by
    rw [_root_.CategoryTheory.ShortComplex.homologyπ_naturality, ← Category.assoc, moduleCatCyclesIso_inv_cycleMap,
      Category.assoc]
  exact ConcreteCategory.congr_hom h x

set_option backward.isDefEq.respectTransparency false in
/-- 短复形的逆序线性对偶具有反变函子性。 -/
def linearDualMap {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T) :
    (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual T) ⟶ (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual S) where
  τ₁ := ModuleCat.ofHom f.τ₃.hom.dualMap
  τ₂ := ModuleCat.ofHom f.τ₂.hom.dualMap
  τ₃ := ModuleCat.ofHom f.τ₁.hom.dualMap
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro phi
    change Module.Dual R T.X₃ at phi
    apply LinearMap.ext
    intro x
    exact congrArg phi (ConcreteCategory.congr_hom f.comm₂₃ x).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro phi
    change Module.Dual R T.X₂ at phi
    apply LinearMap.ext
    intro x
    exact congrArg phi (ConcreteCategory.congr_hom f.comm₁₂ x).symm

end CommRing

section Field
variable {R : Type u} [Field R]

set_option backward.isDefEq.respectTransparency false in
/-- 泛系数定理给出的配对直接在普通循环上对对偶循环求值，
无须选取生成元或代表元。 -/
lemma linearDualHomologyEquiv_class_apply_class (S : ShortComplex (ModuleCat.{u} R))
    (phi : LinearMap.ker S.f.hom.dualMap) (x : LinearMap.ker S.g.hom) :
    (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDualHomologyEquiv S) ((moduleCatHomologyClass (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual S)) phi)
        ((moduleCatHomologyClass S) x) = (phi.1 : Module.Dual R S.X₂) x.1 := by
  change (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.dualHomologyComparisonExplicit S)
      ((_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual S).moduleCatHomologyIso.hom.hom
        ((_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual S).moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk phi)))
      (S.moduleCatHomologyIso.hom.hom
        (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk x))) =
      (phi.1 : Module.Dual R S.X₂) x.1
  have hphi := ConcreteCategory.congr_hom
    (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual S).moduleCatHomologyIso.inv_hom_id (Submodule.Quotient.mk phi)
  have hx := ConcreteCategory.congr_hom
    S.moduleCatHomologyIso.inv_hom_id (Submodule.Quotient.mk x)
  change (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual S).moduleCatHomologyIso.hom.hom
    ((_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual S).moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk phi)) =
      Submodule.Quotient.mk phi at hphi
  change S.moduleCatHomologyIso.hom.hom
    (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk x at hx
  rw [hphi, hx]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- 泛系数等价关于复形是自然的。 -/
theorem linearDualHomologyEquiv_naturality
    {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T)
    (alpha : (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual T).homology) :
    (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDualHomologyEquiv S) ((homologyMap (linearDualMap f)).hom alpha) =
      (homologyMap f).hom.dualMap ((_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDualHomologyEquiv T) alpha) := by
  obtain ⟨phi, rfl⟩ := (moduleCatHomologyClass_surjective (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual T)) alpha
  apply LinearMap.ext
  intro c
  obtain ⟨x, rfl⟩ := (moduleCatHomologyClass_surjective S) c
  change (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDualHomologyEquiv S)
      ((homologyMap (linearDualMap f)).hom ((moduleCatHomologyClass (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual T)) phi))
      ((moduleCatHomologyClass S) x) =
    (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDualHomologyEquiv T) ((moduleCatHomologyClass (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual T)) phi)
      ((homologyMap f).hom ((moduleCatHomologyClass S) x))
  rw [moduleCatHomologyClass_naturality, moduleCatHomologyClass_naturality,
    linearDualHomologyEquiv_class_apply_class, linearDualHomologyEquiv_class_apply_class]
  rfl

end Field

end ShortComplex
end CategoryTheory

namespace HomologicalComplex
open _root_.HomologicalComplex

section CommRing
variable {R : Type u} [CommRing R]
  {K L : ChainComplex (ModuleCat.{u} R) ℕ}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 逐次给出的短复形对偶识别保持映射。 -/
lemma linearDualCochainComplexScIso_naturality (f : K ⟶ L) (n : ℕ) :
    (shortComplexFunctor (ModuleCat R) (.up ℕ) n).map (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap f) ≫
      (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplexScIso K n).hom =
    (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplexScIso L n).hom ≫
      _root_.OAI.Algebra.Homology.LinearDualNaturality.CategoryTheory.ShortComplex.linearDualMap ((shortComplexFunctor (ModuleCat R) (.down ℕ) n).map f) := rfl

end CommRing

section Field
variable {R : Type u} [Field R]
  {K L : ChainComplex (ModuleCat.{u} R) ℕ}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 泛系数同构使对偶上链映射与同调映射的
对偶相对应。 -/
lemma linearDualHomologyEquiv_naturality (f : K ⟶ L) (n : ℕ)
    (a : (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex L).homology n) (z : K.homology n) :
    _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualHomologyEquiv K n (homologyMap (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap f) n a) z =
      _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualHomologyEquiv L n a (homologyMap f n z) := by
  have h := congrArg (ShortComplex.homologyFunctor (ModuleCat R)).map
    (linearDualCochainComplexScIso_naturality f n)
  rw [Functor.map_comp, Functor.map_comp] at h
  have ha := ConcreteCategory.congr_hom h a
  change (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDualHomologyEquiv (K.sc n))
    (ShortComplex.homologyMap (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplexScIso K n).hom
      (homologyMap (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap f) n a)) z = _
  rw [show ShortComplex.homologyMap (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplexScIso K n).hom
      (homologyMap (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap f) n a) =
    ShortComplex.homologyMap
      (_root_.OAI.Algebra.Homology.LinearDualNaturality.CategoryTheory.ShortComplex.linearDualMap ((shortComplexFunctor (ModuleCat R) (.down ℕ) n).map f))
      (ShortComplex.homologyMap (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplexScIso L n).hom a) from ha]
  exact congrArg (fun α => α z) (_root_.OAI.Algebra.Homology.LinearDualNaturality.CategoryTheory.ShortComplex.linearDualHomologyEquiv_naturality _ _)

end Field

end HomologicalComplex

end

end OAI.Algebra.Homology.LinearDualNaturality

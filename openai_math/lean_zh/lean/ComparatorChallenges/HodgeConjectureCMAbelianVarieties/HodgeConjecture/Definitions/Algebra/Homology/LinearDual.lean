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
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import HodgeConjecture.Mathlib.LinearAlgebra.Quotient.Basic
import HodgeConjecture.Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OAI.Algebra.Homology.LinearDual

open _root_.CategoryTheory
open _root_.CategoryTheory.ShortComplex
open _root_.HomologicalComplex

/-!
# 模复形的线性对偶

逐次取对偶可将非负分次的链复形变为上链复形，
其 `n` 次短复形是原短复形的逆序对偶。对偶化对映射、
同构、链同伦和链同伦等价均具有反变函子性，
因而可以将这些结构传递到对偶上链复形上。以上结论
在交换环上均成立。

在域上，逆序对偶的同调与同调的对偶典范同构，且无须假设
有限维，这就是 `linearDualHomologyEquiv`。在环上，比较映射
`dualHomologyComparisonExplicit` 仍然存在，但未必是双射。相应地，下文的每个命名空间
都分为 `CommRing` 和 `Field` 两节。
-/

noncomputable section

open _root_.CategoryTheory Limits

universe u

namespace CategoryTheory
open _root_.CategoryTheory
namespace ShortComplex
open _root_.CategoryTheory
open _root_.CategoryTheory.ShortComplex

section CommRing
variable {R : Type u} [CommRing R]

attribute [local implicit_reducible] ShortComplex.moduleCatMk ShortComplex.moduleCatLeftHomologyData

/-- 设 `R` 为交换环，`S` 为序列 `A → B → C`，它由 `R`-模组成且两映射的复合为零。
其逆序对偶是序列 `Hom_R(C,R) → Hom_R(B,R) → Hom_R(A,R)`，其中的映射由
与 `S` 中的相应映射作预复合给出。 -/
abbrev linearDual (S : ShortComplex (ModuleCat.{u} R)) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk S.g.hom.dualMap S.f.hom.dualMap (by ext; simp)

/-- 设 `R` 为交换环，`A → B → C` 是两映射复合为零的模序列。
若 `B` 上的泛函在 `A` 的像上为零，则可将其限制到循环上并下降到 `ker(B →
C)/im(A → B)`。这里给出由此得到的从对偶复形中的循环到同调上泛函的线性映射。 -/
@[simps]
def dualCycleToHomologyFunctional (S : ShortComplex (ModuleCat.{u} R)) :
    LinearMap.ker S.f.hom.dualMap →ₗ[R]
      Module.Dual R S.moduleCatLeftHomologyData.H where
  toFun φ := (LinearMap.range S.moduleCatToCycles).liftQ
    (φ.1.comp (LinearMap.ker S.g.hom).subtype) (by
      rintro _ ⟨x, rfl⟩
      have := LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2) x
      simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at this
      simpa [moduleCatToCycles, S.f.hom.codRestrict_apply S.g.hom.ker (h := moduleCat_zero_apply S)])
  map_add' φ ψ := by
    generalize_proofs
    simp [LinearMap.add_comp, _root_.OAI.LinearAlgebra.Foundations.QuotientBasic.Submodule.liftQ_add S.moduleCatToCycles.range, *]
  map_smul' a φ := by
    generalize_proofs
    simp [LinearMap.smul_comp, _root_.OAI.LinearAlgebra.Foundations.QuotientBasic.Submodule.liftQ_smul S.moduleCatToCycles.range, *]

lemma dualCycleToHomologyFunctional_vanishes_on_boundaries
    (S : ShortComplex (ModuleCat.{u} R)) :
    LinearMap.range ((linearDual S).moduleCatToCycles) ≤
      LinearMap.ker (dualCycleToHomologyFunctional S) := by
  rintro _ ⟨(ψ : Module.Dual R S.X₃), rfl⟩
  simp [dualCycleToHomologyFunctional]
  ext z
  induction z using Submodule.Quotient.induction_on with
  | H z => simp [moduleCatToCycles, S.g.hom.dualMap_apply]

/-- 设 `R` 为交换环，`S = (A → B → C)` 是两映射复合为零的模序列。
这个从逆序对偶的同调到 `Hom_R(H(S), R)` 的线性映射将
泛函 `φ` 的类与循环 `z` 的类配对，配对值为 `φ(z)`。两个同调群
都用商模表示。 -/
def dualHomologyComparisonExplicit (S : ShortComplex (ModuleCat.{u} R)) :
    (linearDual S).moduleCatLeftHomologyData.H →ₗ[R]
      Module.Dual R S.moduleCatLeftHomologyData.H :=
  (LinearMap.range (linearDual S).moduleCatToCycles).liftQ
    (dualCycleToHomologyFunctional S)
    (dualCycleToHomologyFunctional_vanishes_on_boundaries S)

@[simp]
lemma dualHomologyComparisonExplicit_mk_apply_mk
    (S : ShortComplex (ModuleCat.{u} R))
    (φ : LinearMap.ker S.f.hom.dualMap) (z : LinearMap.ker S.g.hom) :
    (dualHomologyComparisonExplicit S) (Submodule.Quotient.mk φ)
        (Submodule.Quotient.mk z) = φ.1 z.1 :=
  rfl

end CommRing

section Field
variable {R : Type u} [Field R]

attribute [local implicit_reducible] ShortComplex.moduleCatMk ShortComplex.moduleCatLeftHomologyData

lemma dualHomologyComparisonExplicit_surjective
    (S : ShortComplex (ModuleCat.{u} R)) :
    Function.Surjective (dualHomologyComparisonExplicit S) := by
  intro α
  let φ : Module.Dual R S.X₂ :=
    Subspace.dualLift (LinearMap.ker S.g.hom) <| α.comp (LinearMap.range S.moduleCatToCycles).mkQ
  have hφ : φ ∈ LinearMap.ker S.f.hom.dualMap := LinearMap.mem_ker.2 <| LinearMap.ext fun x ↦ by
    simpa [φ, Subspace.dualLift_of_mem (LinearMap.mem_ker.2 <| S.moduleCat_zero_apply x)] using!
      congr(α $((Submodule.Quotient.mk_eq_zero _).2 <| S.moduleCatToCycles.mem_range_self x))
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, ?_⟩
  ext z
  induction z using Submodule.Quotient.induction_on with
  | _ z => simp +zetaDelta [Submodule.mkQ_apply _]

lemma dualHomologyComparisonExplicit_injective
    (S : ShortComplex (ModuleCat.{u} R)) :
    Function.Injective (dualHomologyComparisonExplicit S) := by
  intro a b hab
  induction a using Submodule.Quotient.induction_on with
  | _ φ =>
    induction b using Submodule.Quotient.induction_on with
    | _ ψ =>
      rw [Submodule.Quotient.eq]
      have hzero : (dualCycleToHomologyFunctional S) (φ - ψ) = 0 :=
        ((dualCycleToHomologyFunctional S).map_sub φ ψ).trans (sub_eq_zero.2 hab)
      have hv : (φ - ψ).1 ∈ (LinearMap.ker S.g.hom).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro z hz
        exact LinearMap.congr_fun hzero (Submodule.Quotient.mk ⟨z, hz⟩)
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hv
      obtain ⟨η, hη⟩ := hv
      exact ⟨η, Subtype.ext hη⟩

/-- 设 `R` 为域，`S = (A → B → C)` 是两映射复合为零的向量空间序列。
在循环上对对偶上闭链求值给出线性等价 `H(S*) ≃ Hom_R(H(S), R)`，
其中 `S*` 是逆序对偶序列。这里无须假设有限维。 -/
def linearDualHomologyEquiv (S : ShortComplex (ModuleCat.{u} R)) :
    (linearDual S).homology ≃ₗ[R] Module.Dual R S.homology :=
  (linearDual S).moduleCatHomologyIso.toLinearEquiv.trans <|
    (LinearEquiv.ofBijective (dualHomologyComparisonExplicit S)
      ⟨(dualHomologyComparisonExplicit_injective S),
        (dualHomologyComparisonExplicit_surjective S)⟩).trans <|
      S.moduleCatHomologyIso.toLinearEquiv.dualMap

end Field

end ShortComplex
end CategoryTheory

namespace HomologicalComplex
open _root_.HomologicalComplex

section CommRing
variable {R : Type u} [CommRing R]

/-- 设 `R` 为交换环，`K` 为非负次的 `R`-模链复形。它的
对偶上链复形以 `Hom_R(K_n, R)` 为 `n` 次项，上边界映射为 `φ ↦ φ ∘ ∂`，其中 `∂ :
K_{n+1} → K_n` 是 `K` 的边界映射。 -/
@[implicit_reducible, simps -isSimp X d]
def linearDualCochainComplex (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    CochainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (Module.Dual R (K.X n))
  d i j := ModuleCat.ofHom (K.d j i).hom.dualMap
  shape i j := by simp +contextual
  d_comp_d' i j k h1 h2 := by
    simp [← ModuleCat.ofHom_comp, LinearMap.dualMap_comp_dualMap, ← ModuleCat.hom_comp]

attribute [simp] HomologicalComplex.linearDualCochainComplex_X

@[simp]
lemma linearDualCochainComplex_d_succ (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    ((linearDualCochainComplex K)).d n (n + 1) =
      ModuleCat.ofHom (K.d (n + 1) n).hom.dualMap := rfl

attribute [local implicit_reducible] shortComplexFunctor' shortComplexFunctor
/-- 设 `R` 为交换环，`K` 为非负次的 `R`-模链复形。对每个 `n`，
这里把对偶上链复形中以 `n` 次项为中心的三项与
以 `n` 次项为中心的 `K` 中三项的逆序线性对偶相等同，且包括相邻的微分。 -/
@[implicit_reducible]
def linearDualCochainComplexScIso (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (linearDualCochainComplex K).sc n ≅ (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDual (K.sc n)) :=
  have hprev : (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by cases n <;> simp
  have hnext : (ComplexShape.up ℕ).next n = (ComplexShape.down ℕ).prev n := by simp
  (linearDualCochainComplex K).isoSc' (c := ComplexShape.up ℕ) _ _ _ hprev hnext --≪≫

variable {K L M : ChainComplex (ModuleCat.{u} R) ℕ}

/-- 设 `R` 为交换环，`f : K → L` 为非负次链复形之间的映射，这些复形由
`R`-模组成。此对偶上链复形的映射 `L* → K*` 将 `n` 次泛函 `φ` 映为
`φ ∘ f_n`。 -/
@[implicit_reducible, simps f]
def linearDualMap (f : K ⟶ L) :
    (linearDualCochainComplex L) ⟶ (linearDualCochainComplex K) where
  f n := ModuleCat.ofHom (f.f n).hom.dualMap
  comm' _ _ _ := by
    rw [linearDualCochainComplex_d, linearDualCochainComplex_d, ← ModuleCat.ofHom_comp,
      LinearMap.dualMap_comp_dualMap, ← ModuleCat.hom_comp, ← ModuleCat.ofHom_comp,
      LinearMap.dualMap_comp_dualMap, ← ModuleCat.hom_comp, f.comm]

@[simp]
lemma linearDualMap_id (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    linearDualMap (𝟙 K) = 𝟙 (linearDualCochainComplex K) :=
  rfl

@[simp]
lemma linearDualMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    linearDualMap (f ≫ g) = linearDualMap g ≫ linearDualMap f :=
  rfl

/-- 设 `R` 为交换环，`e : K ≅ L` 为非负次链复形之间的同构，这些复形由
`R`-模组成。与 `e` 作预复合得到对偶上链复形的同构 `L* ≅ K*`，
其逆映射由与 `e⁻¹` 作预复合给出。 -/
@[implicit_reducible]
def linearDualIso (e : K ≅ L) :
    (linearDualCochainComplex L) ≅ (linearDualCochainComplex K) where
  hom := linearDualMap e.hom
  inv := linearDualMap e.inv
  hom_inv_id := by rw [← linearDualMap_comp, e.inv_hom_id, linearDualMap_id]
  inv_hom_id := by rw [← linearDualMap_comp, e.hom_inv_id, linearDualMap_id]

end CommRing

section Field
variable {R : Type u} [Field R]

/-- 设 `R` 为域，`K` 为非负次的 `R`-向量空间链复形。在循环上
对上闭链求值得到线性等价 `H^n(Hom_R(K,R)) ≃ Hom_R(H_n(K), R)`。
这里无须假设有限维。 -/
def linearDualHomologyEquiv (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (linearDualCochainComplex K).homology n ≃ₗ[R] Module.Dual R (K.homology n) :=
  (ShortComplex.homologyMapIso (linearDualCochainComplexScIso K n)).toLinearEquiv.trans
    (_root_.OAI.Algebra.Homology.LinearDual.CategoryTheory.ShortComplex.linearDualHomologyEquiv (K.sc n))

end Field

end HomologicalComplex

end

end OAI.Algebra.Homology.LinearDual

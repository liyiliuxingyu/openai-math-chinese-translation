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
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Topology.IsLocalHomeomorph

namespace OAI.AlgebraicGeometry.ComplexPoint.Localization

/-!
# 局部化的复点

从 `S[1/f]` 出发的复代数同态空间典范同胚于
从 `S` 出发且在 `f` 上取值非零的复代数同态所成的开子空间。正向映射是限制映射。
将局部化后的元素表示为分式，即可证明延拓映射的连续性，
其中分母是 `f` 的幂。

这里不涉及概形的复点，因而相关内容放在命名空间
`AlgebraicGeometry.ComplexAlgHom` 中。这里使用的仿射概形复点的代数模型
是从其截面环出发的 `ℂ`-代数同态空间。
-/

section

open scoped _root_.Topology

open _root_.Topology

section
namespace ComplexAlgHom

open ComplexPoint _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

noncomputable section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- 与复代数同构作预复合给出取复数值的代数同态
之间的等价。 -/
def precompAlgEquiv (e : A ≃ₐ[ℂ] B) : (B →ₐ[ℂ] ℂ) ≃ (A →ₐ[ℂ] ℂ) :=
  AlgEquiv.arrowCongr e.symm (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)

lemma continuous_precompAlgEquiv (e : A ≃ₐ[ℂ] B) :
    Continuous (precompAlgEquiv e) := by
  rw [continuous_induced_rng]
  exact continuous_pi fun a ↦ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply B (e a)

lemma continuous_precompAlgEquiv_symm (e : A ≃ₐ[ℂ] B) :
    Continuous (precompAlgEquiv e).symm := by
  rw [continuous_induced_rng]
  exact continuous_pi fun b ↦ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply A (e.symm b)

/-- 在逐点收敛拓扑下，与复代数同构作预复合给出
同胚。 -/
def precompAlgEquivHomeomorph (e : A ≃ₐ[ℂ] B) :
    (B →ₐ[ℂ] ℂ) ≃ₜ (A →ₐ[ℂ] ℂ) where
  toEquiv := precompAlgEquiv e
  continuous_toFun := continuous_precompAlgEquiv e
  continuous_invFun := continuous_precompAlgEquiv_symm e

variable (S : Type) [CommRing S] [Algebra ℂ S]

/-- 使 `f` 取值非零的复代数同态所成的开子空间。 -/
abbrev nonvanishingAlgHom (f : S) := {u : S →ₐ[ℂ] ℂ // u f ≠ 0}

/-- 将代数同态从 `S[1/f]` 限制到 `S`，同时记录相应的
非零性质。 -/
def localizationAwayAlgHomRestriction (f : S) (u : Localization.Away f →ₐ[ℂ] ℂ) :
    nonvanishingAlgHom S f :=
  ⟨u.comp (IsScalarTower.toAlgHom ℂ S (Localization.Away f)),
    ((IsLocalization.Away.algebraMap_isUnit f).map u).ne_zero⟩

/-- 将在 `f` 上取值非零的代数同态延拓到 `S[1/f]`。 -/
def nonvanishingAlgHomExtension (f : S) (u : nonvanishingAlgHom S f) :
    Localization.Away f →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.mpr u.2)

@[simp]
lemma nonvanishingAlgHomExtension_algebraMap (f : S) (u : nonvanishingAlgHom S f) (s : S) :
    nonvanishingAlgHomExtension S f u (algebraMap S (Localization.Away f) s) = u.1 s := by
  exact IsLocalization.Away.lift_eq f (isUnit_iff_ne_zero.mpr u.2) s

@[simp]
lemma localizationAwayAlgHomRestriction_apply (f : S)
    (u : Localization.Away f →ₐ[ℂ] ℂ) (s : S) :
    (localizationAwayAlgHomRestriction S f u).1 s =
      u (algebraMap S (Localization.Away f) s) :=
  rfl

/-- 从 `S[1/f]` 出发的同态与从 `S` 出发且
在 `f` 上取值非零的同态之间的代数等价。 -/
def localizationAwayAlgHomEquiv (f : S) :
    (Localization.Away f →ₐ[ℂ] ℂ) ≃ nonvanishingAlgHom S f where
  toFun := localizationAwayAlgHomRestriction S f
  invFun := nonvanishingAlgHomExtension S f
  left_inv u := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (.powers f)
    refine DFunLike.ext _ _ fun s ↦ ?_
    change nonvanishingAlgHomExtension S f (localizationAwayAlgHomRestriction S f u)
      (algebraMap S (Localization.Away f) s) = u (algebraMap S (Localization.Away f) s)
    rw [nonvanishingAlgHomExtension_algebraMap, localizationAwayAlgHomRestriction_apply]
  right_inv u := by
    apply Subtype.ext
    exact AlgHom.coe_ringHom_injective
      (DFunLike.ext _ _ (nonvanishingAlgHomExtension_algebraMap S f u))

lemma continuous_localizationAwayAlgHomEquiv (f : S) :
    Continuous (localizationAwayAlgHomEquiv S f) := by
  apply Continuous.subtype_mk
  rw [continuous_induced_rng]
  exact continuous_pi fun s ↦
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply (Localization.Away f) (algebraMap S _ s)

lemma localizationAwayAlgHomEquiv_symm_apply_eq_div (f : S)
    (x : Localization.Away f) :
    ∃ (n : ℕ) (a : S), ∀ u : nonvanishingAlgHom S f,
      (localizationAwayAlgHomEquiv S f).symm u x = u.1 a / u.1 f ^ n := by
  obtain ⟨n, a, hxa⟩ := IsLocalization.Away.surj f x
  refine ⟨n, a, fun u ↦ ?_⟩
  have h := congrArg (nonvanishingAlgHomExtension S f u) hxa
  change nonvanishingAlgHomExtension S f u x = u.1 a / u.1 f ^ n
  apply (eq_div_iff (pow_ne_zero n u.2)).2
  simpa only [map_mul, map_pow, nonvanishingAlgHomExtension_algebraMap] using h

lemma continuous_localizationAwayAlgHomEquiv_symm (f : S) :
    Continuous (localizationAwayAlgHomEquiv S f).symm := by
  rw [continuous_induced_rng]
  refine continuous_pi fun x ↦ ?_
  obtain ⟨n, a, h⟩ := localizationAwayAlgHomEquiv_symm_apply_eq_div S f x
  have ha : Continuous (fun u : nonvanishingAlgHom S f ↦ u.1 a) :=
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply S a).comp continuous_subtype_val
  have hf : Continuous (fun u : nonvanishingAlgHom S f ↦ u.1 f) :=
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply S f).comp continuous_subtype_val
  exact (ha.div (hf.pow n) fun u ↦ pow_ne_zero n u.2).congr fun u ↦ (h u).symm

/-- `S[1/f]` 的复点空间同胚于 `f` 的非零点集，后者位于
`S` 的复点空间中。 -/
def localizationAwayAlgHomHomeomorph (f : S) :
    (Localization.Away f →ₐ[ℂ] ℂ) ≃ₜ nonvanishingAlgHom S f where
  toEquiv := localizationAwayAlgHomEquiv S f
  continuous_toFun := continuous_localizationAwayAlgHomEquiv S f
  continuous_invFun := continuous_localizationAwayAlgHomEquiv_symm S f

/-- 将 `S[1/f]` 的复点限制为 `S` 的复点，同时忘掉非零性的
证明。 -/
def localizationAwayAlgHomMap (f : S) :
    (Localization.Away f →ₐ[ℂ] ℂ) → (S →ₐ[ℂ] ℂ) :=
  fun u ↦ (localizationAwayAlgHomRestriction S f u).1

lemma isOpen_nonvanishingAlgHom (f : S) :
    IsOpen {u : S →ₐ[ℂ] ℂ | u f ≠ 0} :=
  isOpen_ne_fun (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply S f) continuous_const

/-- 从 `S[1/f]` 作限制，可将它的复点空间与
`S` 的复点空间中的一个开子空间相等同。 -/
lemma isOpenEmbedding_localizationAwayAlgHomMap (f : S) :
    IsOpenEmbedding (localizationAwayAlgHomMap S f) :=
  (isOpen_nonvanishingAlgHom S f).isOpenEmbedding_subtypeVal.comp
    (localizationAwayAlgHomHomeomorph S f).isOpenEmbedding

end


end ComplexAlgHom
end

end

end OAI.AlgebraicGeometry.ComplexPoint.Localization

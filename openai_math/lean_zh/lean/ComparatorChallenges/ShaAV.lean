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

This file was modified.
-/
/-
所复制的 Mathlib 源码由 Edison Xie 和 David Kurniadi Angdinata 编写。版权所有 © 2026 年 Edison Xie，保留所有权利，按 LICENSE 所述的 Apache 2.0 许可证发布。原署名如下。
Copyright (c) 2026 Edison Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, David Kurniadi Angdinata
-/
module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
public import Mathlib

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory

universe u v

/-- 限制到每个局部 Galois 群后都为零的类。 -/
noncomputable def tateShafarevich {K : Type u} {V : Type v} [Field K]
    (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) :
    AddSubgroup (continuousCohomology n A) :=
  ⨅ v, (map (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom.toAddMonoidHom.ker

end ContinuousCohomology

noncomputable section

namespace SAV

open AlgebraicGeometry CategoryTheory
open scoped MonObj

/-- 域上的阿贝尔簇。 -/
structure AbVar (k : Type) [Field k] where
  sch : Over (Spec (.of k))
  [proper : IsProper sch.hom]
  [integral : GeometricallyIntegral sch.hom]
  [group : GrpObj sch]

attribute [instance] AbVar.proper AbVar.integral AbVar.group

/-- 将 `Spec R` 看作 `k` 上的概形。 -/
abbrev spec (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

/-- `k` 上的概形范畴中 `Spec` 在态射上的作用。 -/
def specMap (f : R →ₐ[k] S) : spec k S ⟶ spec k R :=
  (algSpec (.of k)).map (CommAlgCat.ofHom f).op

namespace AbVar

variable (A : AbVar k)

instance : IsCommMonObj A.sch :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.sch

/-- `A` 在一个 `k` 代数上的点，采用加法记号。 -/
def Point (R : Type) [CommRing R] [Algebra k R] : Type :=
  Additive (spec k R ⟶ A.sch)

instance : AddCommGroup (A.Point R) := by unfold Point; infer_instance

/-- 由 `k` 代数同态诱导的点群之间的映射。 -/
def map (f : R →ₐ[k] S) : A.Point R →+ A.Point S where
  toFun P := Additive.ofMul (specMap f ≫ Additive.toMul P)
  map_zero' := MonObj.comp_one (M := A.sch) (specMap f)
  map_add' P Q := MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q)

local instance : TopologicalSpace (A.Point (AlgebraicClosure k)) := ⊥
local instance : DiscreteTopology (A.Point (AlgebraicClosure k)) := ⟨rfl⟩

/-- 几何点集赋予离散拓扑后其上的自然 Galois 作用。 -/
def galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup k) := .of <|
  .ofMonoidHom {
    toFun σ := { __ := (A.map σ.toAlgHom).toIntLinearMap }
    map_one' := by
      ext P
      have h : specMap (AlgHom.id k (AlgebraicClosure k)) = 𝟙 _ :=
        (algSpec (.of k)).map_id (.op (CommAlgCat.of k (AlgebraicClosure k)))
      change specMap (AlgHom.id k (AlgebraicClosure k)) ≫ Additive.toMul P = Additive.toMul P
      rw [h, Category.id_comp]
    map_mul' σ τ := by
      ext P
      have h : specMap (σ.toAlgHom.comp τ.toAlgHom) =
          specMap σ.toAlgHom ≫ specMap τ.toAlgHom :=
        (algSpec (.of k)).map_comp (CommAlgCat.ofHom σ.toAlgHom).op (CommAlgCat.ofHom τ.toAlgHom).op
      change specMap (σ.toAlgHom.comp τ.toAlgHom) ≫ Additive.toMul P = _
      rw [h, Category.assoc]
      rfl }

open IsDedekindDomain NumberField

/-- 一次连续 Galois 上同调群中，限制到每个无穷位和有限位后
都为零的类所构成的子群。 -/
def tateShafarevich [NumberField k] :
    AddSubgroup <| continuousCohomology 1 A.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace k ↦ v.Completion) A.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 k ↦ v.adicCompletion k) A.galoisRepresentation 1

theorem finite_tateShafarevich (k : Type) [Field k] [NumberField k] (A : AbVar k) :
    Finite A.tateShafarevich := by
  sorry

end AbVar

end SAV

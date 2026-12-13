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
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import OAI.Algebra.Homology.HomComplexSingle
import OAI.Algebra.Homology.Notation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # Hom 复形上的预复合 -/

namespace OAI.Algebra.Homology.HomComplexPrecomp.CochainComplex.HomComplex

noncomputable section

open _root_.CochainComplex
open _root_.CochainComplex.HomComplex

/-!
# Hom 复形上的预复合

给定链映射 `g: K' → K`，预复合 `Hom^•(K, L) → Hom^•(K', L)` 是复形映射。
它在上同调类上诱导的映射与同调上的映射相对应。
-/

open _root_.CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C]
  {K K' : CochainComplex C ℤ} (g : K' ⟶ K) (L : CochainComplex C ℤ)

/-- Hom 复形上与链映射的预复合。 -/
def precompMap : HomComplex K L ⟶ HomComplex K' L where
  f n := AddCommGrpCat.ofHom
    { toFun z := (Cochain.ofHom g).comp z (zero_add n)
      map_zero' := by simp
      map_add' _ _ := Cochain.comp_add _ _ _ _ }
  comm' n m _ := by
    ext z
    exact δ_ofHom_comp g z m

/-- 上闭链上与链映射的预复合。 -/
def precompCocycle (n : ℤ) : Cocycle K L n →+ Cocycle K' L n where
  toFun z := z.precomp g
  map_zero' := by ext; simp [Cocycle.precomp]
  map_add' x y := by ext; simp [Cocycle.precomp, Cochain.comp_add]

/-- 上同调类上与链映射的预复合。 -/
def precompClass (n : ℤ) : CohomologyClass K L n →+ CohomologyClass K' L n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom K' L n).comp (precompCocycle g L n)) (by
      intro z hz
      obtain ⟨m, hm, a, ha⟩ := hz
      change CohomologyClass.mk (z.precomp g) = 0
      rw [CohomologyClass.mk_eq_zero_iff]
      refine ⟨m, hm, (Cochain.ofHom g).comp a (zero_add m), ?_⟩
      rw [δ_ofHom_comp, ha]
      rfl)

@[simp]
lemma precompClass_mk (n : ℤ) (z : Cocycle K L n) :
    precompClass g L n (CohomologyClass.mk z) = CohomologyClass.mk (z.precomp g) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 预复合在上闭链和上同调类上的映射刻画了它在同调上的映射。 -/
def precompLeftHomologyMapData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat ℤᵘᵖ n).map (precompMap g L))
      (leftHomologyData K L n) (leftHomologyData K' L n) where
  φK := AddCommGrpCat.ofHom (precompCocycle g L n)
  φH := AddCommGrpCat.ofHom (precompClass g L n)
  commi := rfl
  commf' := by
    apply (cancel_mono (leftHomologyData K' L n).i).1
    rw [Category.assoc, show
      AddCommGrpCat.ofHom (precompCocycle g L n) ≫ (leftHomologyData K' L n).i =
        (leftHomologyData K L n).i ≫ (precompMap g L).f n from rfl,
      ← Category.assoc, ShortComplex.LeftHomologyData.f'_i,
      Category.assoc, ShortComplex.LeftHomologyData.f'_i]
    exact ((HomologicalComplex.shortComplexFunctor AddCommGrpCat ℤᵘᵖ n).map
      (precompMap g L)).comm₁₂.symm
  commπ := rfl

lemma homologyAddEquiv_precompMap (n : ℤ) (x : (HomComplex K L).homology n) :
    homologyAddEquiv K' L n (HomologicalComplex.homologyMap (precompMap g L) n x) =
      precompClass g L n (homologyAddEquiv K L n x) :=
  ConcreteCategory.congr_hom (precompLeftHomologyMapData g L n).homologyMap_comm x

variable [HasZeroObject C]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- 与 `g[0]` 预复合在 `Hom^•(X[0], K)` 上的作用，等同于与 `g` 预复合在 `n ↦ Hom(X, K^n)` 上的作用。 -/
lemma precompMap_single_fromSingleZeroIsoPreadditiveCoyoneda {X X' : C} (g : X' ⟶ X)
    (K : CochainComplex C ℤ) :
    precompMap ((CochainComplex.singleFunctor C 0).map g) K ≫
        (HomComplexSingle.CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X' K).hom =
      (HomComplexSingle.CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda X K).hom ≫
        (NatTrans.mapHomologicalComplex (preadditiveCoyoneda.map g.op) ℤᵘᵖ).app K := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext (fun z => ?_)
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z n (zero_add n)
  change Cochain.fromSingleEquiv (zero_add n)
      ((Cochain.ofHom ((CochainComplex.singleFunctor C 0).map g)).comp
        (Cochain.fromSingleMk f (zero_add n)) (zero_add n)) =
    g ≫ Cochain.fromSingleEquiv (zero_add n) (Cochain.fromSingleMk f (zero_add n))
  rw [← Cochain.fromSingleMk_precomp, Cochain.fromSingleEquiv_fromSingleMk,
    Cochain.fromSingleEquiv_fromSingleMk]

end

end OAI.Algebra.Homology.HomComplexPrecomp.CochainComplex.HomComplex

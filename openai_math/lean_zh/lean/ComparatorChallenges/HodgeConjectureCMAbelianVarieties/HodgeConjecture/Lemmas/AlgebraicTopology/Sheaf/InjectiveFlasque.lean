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
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Topology.Sheaves.Flasque

namespace OAI.AlgebraicTopology.Sheaf.InjectiveFlasque

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 内射层是松层

给定开集 `U`，加法层 `F` 在 `U` 上的截面可由从
`yoneda.obj U` 上的自由阿贝尔预层的层化出发的态射表示。开集之间的
包含映射诱导这些表示层之间的单态射。因此，由内射层的
延拓性质可知，每个限制映射均为满射。
-/

noncomputable section

open _root_.CategoryTheory Limits Opposite _root_.TopologicalSpace

universe u

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{u})

/-- 开子集偏序集上的自由阿贝尔 Yoneda 函子经层化所得的函子。 -/
abbrev freeAbelianYonedaSheaf :
    Opens X ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  yoneda ⋙
    (Functor.whiskeringRight (Opens X)ᵒᵖ (Type u) AddCommGrpCat.{u}).obj
      AddCommGrpCat.free ⋙
    presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- 从自由阿贝尔 Yoneda 层出发的态射表示相应开子集上的
截面。 -/
def freeAbelianYonedaSheafHomEquiv (U : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    ((freeAbelianYonedaSheaf X).obj U ⟶ F) ≃ F.presheaf.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).homEquiv _ _).trans <|
    ((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv _ _).trans
      yonedaEquiv

set_option backward.isDefEq.respectTransparency false in
/-- 表示等价将沿包含映射的预复合对应到截面的
限制。 -/
lemma freeAbelianYonedaSheafHomEquiv_naturality
    {U V : Opens X} (i : V ⟶ U)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (g : (freeAbelianYonedaSheaf X).obj U ⟶ F) :
    freeAbelianYonedaSheafHomEquiv X V F
        ((freeAbelianYonedaSheaf X).map i ≫ g) =
      F.obj.map i.op (freeAbelianYonedaSheafHomEquiv X U F g) := by
  change yonedaEquiv
      (((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv _ _)
        (((sheafificationAdjunction (Opens.grothendieckTopology X)
          AddCommGrpCat.{u}).homEquiv _ _)
            ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
              (((Functor.whiskeringRight (Opens X)ᵒᵖ (Type u)
                AddCommGrpCat.{u}).obj AddCommGrpCat.free).map (yoneda.map i)) ≫ g))) = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ i).symm

set_option backward.isDefEq.respectTransparency false in
/-- 拓扑空间上的每个内射阿贝尔群层都是松层。 -/
instance injective_isFlasque
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) [Injective F] :
    F.IsFlasque where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let A := freeAbelianYonedaSheaf X
    let gV : A.obj V.unop ⟶ F :=
      (freeAbelianYonedaSheafHomEquiv X V.unop F).symm s
    let a : A.obj V.unop ⟶ A.obj U.unop := A.map i.unop
    let : Mono a := by
      let W :=
        (Functor.whiskeringRight (Opens X)ᵒᵖ (Type u) AddCommGrpCat.{u}).obj
          AddCommGrpCat.free
      let S := presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      change Mono (S.map (W.map (yoneda.map i.unop)))
      let : Mono (yoneda.map i.unop) := Functor.map_mono yoneda i.unop
      let : Mono (W.map (yoneda.map i.unop)) := Functor.map_mono W (yoneda.map i.unop)
      exact Functor.map_mono S (W.map (yoneda.map i.unop))
    let gU : A.obj U.unop ⟶ F := Injective.factorThru gV a
    refine ⟨freeAbelianYonedaSheafHomEquiv X U.unop F gU, ?_⟩
    calc
      _ = freeAbelianYonedaSheafHomEquiv X V.unop F (a ≫ gU) := by
        simpa only [a, A, Quiver.Hom.op_unop] using
          (freeAbelianYonedaSheafHomEquiv_naturality X i.unop F gU).symm
      _ = freeAbelianYonedaSheafHomEquiv X V.unop F gV := by
        rw [Injective.comp_factorThru]
      _ = s := (freeAbelianYonedaSheafHomEquiv X V.unop F).apply_symm_apply s

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.InjectiveFlasque

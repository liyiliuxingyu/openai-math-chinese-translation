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
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Stalks

namespace OAI.Topology.Sheaves.StalkExact

open _root_.TopCat
open _root_.TopCat.Presheaf

/-!
# 从局部原像推出逐茎正合性

给定阿贝尔群预层的短复形，若在某点附近被第二个映射映为零的任一
截面，经缩小邻域后均有第一个映射下的原像，
则该点处的茎复形正合。这个预层层面的结论用于检验层化后的复形的
正合性，例如奇异上链复形与全纯 de Rham 复形。

该结论应收入 `Mathlib/Topology/Sheaves/Stalks.lean`。待其收入后，
即可删除本文件。
-/

section

open _root_.CategoryTheory _root_.TopologicalSpace

universe u

namespace TopCat
open _root_.TopCat
namespace Presheaf
open _root_.TopCat
open _root_.TopCat.Presheaf

/-- 若每个局部核截面都可在某邻域内提升，则取茎后
得到正合列。作提升之前允许缩小原来的邻域。 -/
lemma stalkExact_of_locallyPrimitive {X : TopCat.{u}}
    (S : ShortComplex (TopCat.Presheaf AddCommGrpCat.{u} X))
    (hlocal : ∀ (x : X) (U : Opens X) (_hx : x ∈ U)
      (s : S.X₂.obj (.op U)), S.g.app (.op U) s = 0 →
        ∃ (V : Opens X) (_hxV : x ∈ V) (i : V ⟶ U) (t : S.X₁.obj (.op V)),
          S.f.app (.op V) t = S.X₂.map i.op s)
    (x : X) :
    (S.map (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro z hz
  obtain ⟨U, hxU, s, rfl⟩ := S.X₂.exists_germ_eq z
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map S.g
      (S.X₂.germ U x hxU s) = 0 at hz
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz
  have hz' : S.X₃.germ U x hxU (S.g.app (.op U) s) =
      S.X₃.germ U x hxU 0 := by
    rw [map_zero]
    exact hz
  obtain ⟨W, hxW, iWU, iWU', hW⟩ :=
    S.X₃.germ_eq x hxU hxU (S.g.app (.op U) s) 0 hz'
  have hWs : S.g.app (.op W) (S.X₂.map iWU.op s) = 0 := by
    rw [← ConcreteCategory.comp_apply, S.g.naturality, ConcreteCategory.comp_apply]
    simpa using hW
  obtain ⟨V, hxV, iVW, t, ht⟩ :=
    hlocal x W hxW (S.X₂.map iWU.op s) hWs
  refine ⟨S.X₁.germ V x hxV t, ?_⟩
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map S.f
      (S.X₁.germ V x hxV t) = S.X₂.germ U x hxU s
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ht,
    S.X₂.germ_res_apply iVW x hxV, S.X₂.germ_res_apply iWU x hxW]

end Presheaf
end TopCat

end

end OAI.Topology.Sheaves.StalkExact

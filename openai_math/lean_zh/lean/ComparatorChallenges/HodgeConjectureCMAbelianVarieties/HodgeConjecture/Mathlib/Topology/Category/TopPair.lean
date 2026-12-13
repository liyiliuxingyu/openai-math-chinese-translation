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
import Mathlib.Topology.Category.TopPair

namespace OAI.Topology.Category.TopPairOf

open _root_.TopPair

/-!
# 由子集之间的映射构造拓扑空间对的映射

Mathlib 利用两个 `TopCat` 态射和一个交换方块构造 `TopPair` 的态射。
对于由 `TopPair.ofSubset` 得到的空间对，第二个态射总是第一个态射的限制，
故本文件从一个空间映射构造空间对的态射及同构。
-/

universe u

open _root_.CategoryTheory

noncomputable section

namespace TopPair
open _root_.TopPair

variable {X Y : TopCat.{u}} {A : Set X} {B : Set Y}

/-- 空间对的态射 `(X, A) ⟶ (Y, B)`，由满足
 `f '' A ⊆ B` 的映射 `f : X ⟶ Y` 诱导。 -/
def ofSubsetHom (f : X ⟶ Y) (hf : ∀ a ∈ A, f a ∈ B) :
    TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
  TopPair.ofHom f
    (TopCat.ofHom ⟨fun a => ⟨f a.1, hf a.1 a.2⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

@[simp]
lemma ofSubsetHom_fst_apply (f : X ⟶ Y) (hf : ∀ a ∈ A, f a ∈ B) (x : X) :
    TopPair.Hom.fst (ofSubsetHom f hf) x = f x :=
  rfl

@[simp]
lemma ofSubsetHom_snd_apply (f : X ⟶ Y) (hf : ∀ a ∈ A, f a ∈ B) (a : A) :
    (TopPair.Hom.snd (ofSubsetHom f hf) a).1 = f a.1 :=
  rfl

/-- 空间对的同构 `(X, A) ≅ (Y, B)`，由同胚 `e : X ≃ₜ Y` 诱导，
其中该同胚将 `A` 满射到 `B`。 -/
def isoOfSubset (e : X ≃ₜ Y) (he : ∀ x, e x ∈ B ↔ x ∈ A) :
    TopPair.ofSubset A ≅ TopPair.ofSubset B where
  hom := ofSubsetHom (TopCat.ofHom ⟨e, e.continuous⟩) fun _ ha => (he _).mpr ha
  inv := ofSubsetHom (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩) fun b hb =>
    (he _).mp (by simpa using hb)
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a; exact Subtype.ext (e.symm_apply_apply a.1)
    · ext x; exact e.symm_apply_apply x
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext b; exact Subtype.ext (e.apply_symm_apply b.1)
    · ext y; exact e.apply_symm_apply y

end TopPair

end

end OAI.Topology.Category.TopPairOf

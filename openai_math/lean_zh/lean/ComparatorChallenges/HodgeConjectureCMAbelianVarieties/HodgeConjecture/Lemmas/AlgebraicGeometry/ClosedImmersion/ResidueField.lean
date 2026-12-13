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
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.ClosedImmersion.ResidueField

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.IsClosedImmersion

/-!
# 沿闭浸入的剩余域与局部截面

闭浸入在结构层的茎上诱导满射，因而在剩余域上也诱导满射。由于
域同态都是单射，相应点的剩余域典范同构。

茎上的满射性还表明，闭子概形的一个截面在其定义域中每个点的附近，
都是环境概形某个开集上的截面的限制。正是通过这种局部提升，
才能沿闭浸入传递解析拓扑。
-/

section

open _root_.CategoryTheory Opposite _root_.TopologicalSpace _root_.Topology

section
namespace IsClosedImmersion

variable {A B : Scheme} {i : A ⟶ B}

/-- 闭浸入在剩余域上诱导满射。由于域同态都是单射，
因此可将相应点处的剩余域相等同。 -/
lemma residueFieldMap_surjective [IsClosedImmersion i] (x : A) :
    Function.Surjective (i.residueFieldMap x) := by
  intro y
  obtain ⟨r, rfl⟩ := A.residue_surjective x y
  obtain ⟨s, hs⟩ := i.stalkMap_surjective x r
  refine ⟨B.residue (i x) s, ?_⟩
  change (B.residue (i x) ≫ i.residueFieldMap x) s = _
  exact congrArg (A.residue x) hs

/-- 由闭浸入诱导的剩余域同构。 -/
noncomputable def residueFieldIso [IsClosedImmersion i] (x : A) :
    B.residueField (i x) ≅ A.residueField x :=
  (RingEquiv.ofBijective (i.residueFieldMap x).hom
    ⟨RingHom.injective _, residueFieldMap_surjective x⟩).toCommRingCatIso

lemma residueFieldIso_hom [IsClosedImmersion i] (x : A) :
    (residueFieldIso x).hom = i.residueFieldMap x :=
  rfl

/-- 闭浸入在结构层的茎上诱导的映射是满射。
这一表述从通常的命题中去掉了直像与茎之间的比较。 -/
lemma stalkMap_c_surjective [IsClosedImmersion i] (x : A) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor CommRingCat (i x)).map i.c) := by
  let p := A.presheaf.stalkPushforward CommRingCat i.base x
  let : IsIso p :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      CommRingCat i.isClosedEmbedding.isInducing A.presheaf x
  intro y
  obtain ⟨s, hs⟩ := i.stalkMap_surjective x (p y)
  exact ⟨s, (ConcreteCategory.bijective_of_isIso p).1 hs⟩

/-- 在闭子概形的截面的定义域中，每一点都存在一个邻域，使得该截面在其上
是环境概形上某个截面的限制。 -/
lemma exists_local_ambient_lift [IsClosedImmersion i] (U : B.Opens)
    (t : ((TopCat.Presheaf.pushforward CommRingCat i.base).obj A.presheaf).obj (op U))
    (x : A) (hx : i x ∈ U) :
    ∃ (V : B.Opens) (hVU : V ⟶ U),
      (∃ s : Γ(B, V), (i.c.app (op V)) s =
        (((TopCat.Presheaf.pushforward CommRingCat i.base).obj A.presheaf).map hVU.op) t) ∧
          i x ∈ V := by
  set t_x := ((TopCat.Presheaf.pushforward CommRingCat i.base).obj A.presheaf).germ
    U (i x) hx t with ht_x
  obtain ⟨s_x, hs_x : ((TopCat.Presheaf.stalkFunctor CommRingCat (i x)).map i.c) s_x =
      t_x⟩ := stalkMap_c_surjective x t_x
  obtain ⟨V, hxV, s, rfl⟩ := B.presheaf.exists_germ_eq s_x
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ht_x] at hs_x
  have key_W := ((TopCat.Presheaf.pushforward CommRingCat i.base).obj A.presheaf).germ_eq
    (i x) hxV hx (i.c.app _ s) t hs_x
  obtain ⟨W, hxW, hWV, hWU, h_eq⟩ := key_W
  refine ⟨W, hWU, ⟨B.presheaf.map hWV.op s, ?_⟩, hxW⟩
  convert! h_eq using 1
  simp only [← ConcreteCategory.comp_apply, i.c.naturality]


end IsClosedImmersion
end

end

end OAI.AlgebraicGeometry.ClosedImmersion.ResidueField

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
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Stalks

namespace OAI.AlgebraicTopology.Sheaf.MapOfLocalStalks

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 由局部可表示的茎映射构造常值层上的映射

从某个固定群到各点处的茎的一族加法映射能组合成层映射，
当且仅当每个值均可局部由截面表示。此时利用层的唯一粘合性构造
这一映射。茎上的公式精确给出预先指定的映射，若各茎上的映射均为同构，
便得到层同构。局部可表示性是一个假设，需在每个具体的几何应用中
另行验证。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite

universe u

section
namespace TopCat
open _root_.TopCat

variable {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)

/-- 局部可表示的一族茎元素唯一确定一个整体截面。 -/
theorem existsUnique_section_of_locally_representable
    (g : ∀ x : X, F.presheaf.stalk x)
    (hlocal : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (s : F.presheaf.obj (op U)),
      ∀ (y : X) (hy : y ∈ U), F.presheaf.germ U y hy s = g y) :
    ∃! s : F.presheaf.obj (op ⊤), ∀ x : X, F.presheaf.Γgerm x s = g x := by
  choose U hx s hs using hlocal
  have hcover : (⊤ : Opens X) ≤ iSup U := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf U s := by
    intro x y
    apply TopCat.Presheaf.section_ext F
    intro z hz
    simp only [F.presheaf.germ_res_apply]
    exact (hs x z hz.1).trans (hs y z hz.2).symm
  obtain ⟨t, ht, _⟩ := F.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top)
    hcover s hcompat
  refine ⟨t, ?_, ?_⟩
  · intro x
    rw [← F.presheaf.Γgerm_res_apply (i := homOfLE (show U x ≤ ⊤ from le_top)) x (hx x),
      ht x]
    exact hs x x (hx x)
  · intro t' ht'
    apply TopCat.Presheaf.section_ext F
    intro x _
    change F.presheaf.Γgerm x t' = F.presheaf.Γgerm x t
    rw [ht' x, ← F.presheaf.Γgerm_res_apply (i := homOfLE (show U x ≤ ⊤ from le_top))
      x (hx x), ht x, hs x x (hx x)]

/-- 设 `F` 为拓扑空间 `X` 上的阿贝尔群层。假设在每一点都指定了芽 `g(x) ∈ F_x`，
且每一点都有一个邻域，在其上存在一个截面，该截面在邻域内各点的芽均与
`g` 一致。这就是唯一的整体截面，其在每个 `x` 处的芽都等于
`g(x)`。 -/
def sectionOfLocallyRepresentable
    (g : ∀ x : X, F.presheaf.stalk x)
    (hlocal : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (s : F.presheaf.obj (op U)),
      ∀ (y : X) (hy : y ∈ U), F.presheaf.germ U y hy s = g y) : F.presheaf.obj (op ⊤) :=
  (existsUnique_section_of_locally_representable F g hlocal).exists.choose

/-- 粘合所得截面的芽恰为预先指定的芽。 -/
@[simp]
theorem sectionOfLocallyRepresentable_germ
    (g : ∀ x : X, F.presheaf.stalk x)
    (hlocal : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (s : F.presheaf.obj (op U)),
      ∀ (y : X) (hy : y ∈ U), F.presheaf.germ U y hy s = g y) (x : X) :
    F.presheaf.Γgerm x (sectionOfLocallyRepresentable F g hlocal) = g x :=
  (existsUnique_section_of_locally_representable F g hlocal).exists.choose_spec x

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.MapOfLocalStalks

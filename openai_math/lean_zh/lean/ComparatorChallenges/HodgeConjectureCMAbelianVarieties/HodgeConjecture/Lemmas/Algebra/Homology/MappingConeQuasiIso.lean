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
import Mathlib.Algebra.Homology.DerivedCategory.Basic

namespace OAI.Algebra.Homology.MappingConeQuasiIso

open _root_.CochainComplex
open _root_.CochainComplex.mappingCone

/-!
# 映射锥之间的拟同构

上链复形的交换方块在相应的映射锥之间诱导出映射。若两条
竖直映射都是拟同构，则该诱导映射也是拟同构。证明使用了
导出范畴中可区别三角之间态射的五引理性质。

借助这一范畴论比较，可以从空间及其开补集上的普通上同调比较，
过渡到相应的带支集上同调比较。
-/

noncomputable section

open _root_.CategoryTheory Limits
open _root_.CategoryTheory.Pretriangulated

universe u

namespace CochainComplex
open _root_.CochainComplex
namespace mappingCone
open _root_.CochainComplex
open _root_.CochainComplex.mappingCone

/-- 若交换方块中的两条竖直映射都是拟同构，
则由该交换方块诱导的映射锥之间的映射也是拟同构。 -/
lemma map_quasiIso_of_vertical_quasiIso
    {C : Type u} [Category C] [Abelian C] [HasDerivedCategory C]
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) [QuasiIso a] [QuasiIso b] :
    QuasiIso (map φ₁ φ₂ a b comm) := by
  let tmap := (DerivedCategory.Q.mapTriangle).map
    (triangleMap φ₁ φ₂ a b comm)
  have h₁ : IsIso tmap.hom₁ := by
    change IsIso (DerivedCategory.Q.map a)
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  have h₂ : IsIso tmap.hom₂ := by
    change IsIso (DerivedCategory.Q.map b)
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  have h₃ : IsIso tmap.hom₃ :=
    CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂ tmap
      (DerivedCategory.mappingCone_triangle_distinguished φ₁)
      (DerivedCategory.mappingCone_triangle_distinguished φ₂)
      h₁ h₂
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact h₃

end mappingCone
end CochainComplex

end

end OAI.Algebra.Homology.MappingConeQuasiIso

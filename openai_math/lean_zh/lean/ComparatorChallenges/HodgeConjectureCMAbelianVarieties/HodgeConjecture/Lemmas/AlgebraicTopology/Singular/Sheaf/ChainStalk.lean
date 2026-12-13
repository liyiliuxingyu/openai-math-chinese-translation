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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.Chain
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance

namespace OAI.AlgebraicTopology.Singular.SheafChainStalk

/-!
# 相对奇异链预层的茎

关键的几何事实是，避开一点的奇异单纯形具有紧致的像，
因而在 Hausdorff 空间中也避开该点的某个开邻域。于是可以
将局部相对链复形与对所有开邻域取的余极限等同。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace
open scoped Simplicial

universe u

section
section

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- 在次数 `n` 处对链复形求值，并忘掉其标量作用结构。 -/
def chainDegreeAdditiveFunctor (n : ℕ) : _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory R ⥤ AddCommGrpCat.{u} :=
  HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) n ⋙
    forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

instance chainDegreeAdditiveFunctor_preservesColimits (n : ℕ) :
    PreservesColimitsOfSize.{u, u} (chainDegreeAdditiveFunctor R n) where
  preservesColimitsOfShape {J} _ := by
    unfold chainDegreeAdditiveFunctor
    infer_instance

end
end

end

end OAI.AlgebraicTopology.Singular.SheafChainStalk

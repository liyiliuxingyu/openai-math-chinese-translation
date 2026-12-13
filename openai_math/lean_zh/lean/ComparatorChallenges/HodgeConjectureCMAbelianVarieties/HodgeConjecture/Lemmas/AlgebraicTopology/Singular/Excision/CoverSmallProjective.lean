/-
Copyright 2026 Paul Lezeau and The Formal Conjectures Authors.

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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.CoverSmall
import Mathlib.Algebra.Homology.QuasiIso

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

namespace OAI.AlgebraicTopology.Singular.ExcisionCoverSmallProjective

/-!
本模块移植自 Paul Lezeau 在以下拉取请求中提供的相应文件，
即 `sphere-six-complex` 的拉取请求 #49，遵循 Apache-2.0 许可证。

# 利用投射性归约小链定理

整系数单纯链群是自由阿贝尔群，因而具有投射性。由此可知，对
切除定理论证中所用的非负分次奇异链复形，只需
证明从属于覆盖的小链的包含映射是拟同构。投射性可将这一结论加强为
链同伦等价。
-/

section

noncomputable section

open _root_.AlgebraicTopology _root_.CategoryTheory
open scoped Simplicial

section
section

/-- 若从属于覆盖的小链的包含映射是拟同构，则它也是链同伦
等价，因为所涉及的所有链群都具有投射性。 -/
theorem coverSmallChainApproximation_of_quasiIso
    {i : Type} (X : TopCat) (U : i → Set X)
    (h : QuasiIso (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U)) :
    HomologicalComplex.homotopyEquivalences AddCommGrpCat (ComplexShape.down ℕ)
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U) := by
  let : QuasiIso (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U) := h
  let projectiveInteger : Projective (AddCommGrpCat.of ℤ) :=
    ((forget₂ (ModuleCat ℤ) AddCommGrpCat).asEquivalence.map_projective_iff
      (ModuleCat.of ℤ ℤ)).mpr inferInstance
  let projectiveSmall (n : ℕ) :
      Projective ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).X n) := by
    change Projective
      (∐ fun _ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).obj
          (Opposite.op (SimplexCategory.mk n)) ↦
        AddCommGrpCat.of ℤ)
    infer_instance
  let projectiveFull (n : ℕ) :
      Projective ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n) := by
    change Projective
      (∐ fun _ : (TopCat.toSSet.obj X).obj
          (Opposite.op (SimplexCategory.mk n)) ↦ AddCommGrpCat.of ℤ)
    infer_instance
  exact (ChainComplex.quasiIso_iff_of_projective
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U)).mp (by infer_instance)

end
end

end
end

end OAI.AlgebraicTopology.Singular.ExcisionCoverSmallProjective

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
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClass
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.ChainStalk
import Mathlib.Analysis.Normed.Module.Convex
import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance

namespace OAI.AlgebraicTopology.LocalHomology.CenteredComplexOrientation

/-!
# 移动复坐标嵌入的中心

对连续单射 `F : ℂ^d → ℂ^d`，映射族
`w ↦ F(w + t • v) - F(t • v)` 构成去心空间对之间的同伦。仅由 `F` 的单射性
即可保证该同伦在去心部分避开零点。

特别地，标准的坐标图径向压缩保持任意中心处的精确复局部类
不变。只有在模型的原点处才需要复可微性，且该点处的
导数是恒等映射的正标量倍。
-/

noncomputable section

open _root_.CategoryTheory

section
namespace Singular

variable (d : ℕ)

/-- 将连续单射的中心改到源空间中指定的点。 -/
def centeredComplexEmbeddingPair (F : (Fin d → ℂ) → (Fin d → ℂ))
    (hF : Continuous F) (hFi : Function.Injective F) (v : Fin d → ℂ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d :=
  _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance.Singular.complexPuncturedPairMapOf d (fun w => F (w + v) - F v)
    ((hF.comp (continuous_id.add continuous_const)).sub continuous_const)
    (fun w hw h => hw
      (add_right_cancel (show w + v = 0 + v by simpa using hFi (sub_eq_zero.mp h))))

/-- 将中心从零点移到 `v` 的显式去心空间对同伦。 -/
def centeredComplexEmbeddingPairHomotopy (F : (Fin d → ℂ) → (Fin d → ℂ))
    (hF : Continuous F) (hFi : Function.Injective F) (v : Fin d → ℂ) :
    TopPair.Homotopy (centeredComplexEmbeddingPair d F hF hFi 0)
      (centeredComplexEmbeddingPair d F hF hFi v) where
  fst :=
    { toFun := fun tw : unitInterval × (Fin d → ℂ) =>
        F (tw.2 + (tw.1 : ℝ) • v) - F ((tw.1 : ℝ) • v)
      continuous_toFun := by fun_prop
      map_zero_left := fun w : Fin d → ℂ => by
        change F (w + (0 : ℝ) • v) - F ((0 : ℝ) • v) = F (w + 0) - F 0
        simp
      map_one_left := fun w : Fin d → ℂ => by
        change F (w + (1 : ℝ) • v) - F ((1 : ℝ) • v) = F (w + v) - F v
        simp }
  snd :=
    { toFun := fun tw => ⟨F (tw.2.1 + (tw.1 : ℝ) • v) - F ((tw.1 : ℝ) • v), by
        intro h
        apply tw.2.2
        exact add_right_cancel (show tw.2.1 + (tw.1 : ℝ) • v = 0 + (tw.1 : ℝ) • v by
          simpa using hFi (sub_eq_zero.mp h))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun w => by
        apply Subtype.ext
        change F (w.1 + (0 : ℝ) • v) - F ((0 : ℝ) • v) = F (w.1 + 0) - F 0
        simp
      map_one_left := fun w => by
        apply Subtype.ext
        change F (w.1 + (1 : ℝ) • v) - F ((1 : ℝ) • v) = F (w.1 + v) - F v
        simp }
  w := rfl

/-- 移动中心不改变单射坐标映射在同调上诱导的作用。 -/
theorem centeredComplexEmbeddingPair_relativeHomologyMap_eq
    (F : (Fin d → ℂ) → (Fin d → ℂ)) (hF : Continuous F) (hFi : Function.Injective F)
    (v : Fin d → ℂ) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ n (centeredComplexEmbeddingPair d F hF hFi v) =
      _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ n (centeredComplexEmbeddingPair d F hF hFi 0) :=
  ((_root_.OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance.TopPair.Homotopy.congr_relativeHomologyMap (centeredComplexEmbeddingPairHomotopy d F hF hFi v)) n).symm

/-- 径向坐标压缩映射的整体连续性。 -/
@[fun_prop]
lemma continuous_complexUnivBall (c : Fin d → ℂ) (r : ℝ) :
    Continuous (OpenPartialHomeomorph.univBall c r : (Fin d → ℂ) → (Fin d → ℂ)) :=
  ((OpenPartialHomeomorph.univBall c r).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source c r)).continuous

/-- 径向坐标压缩映射的整体单射性。 -/
lemma injective_complexUnivBall (c : Fin d → ℂ) (r : ℝ) :
    Function.Injective (OpenPartialHomeomorph.univBall c r :
      (Fin d → ℂ) → (Fin d → ℂ)) :=
  ((OpenPartialHomeomorph.univBall c r).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source c r)).injective

/-- 对任意中心，正半径的压缩映射都保持精确归一化的复
局部同调类。 -/
theorem centeredComplexUnivBall_preserves_standardComplexLocalClass
    (c : Fin d → ℂ) (r : ℝ) (hr : 0 < r) (v : Fin d → ℂ) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d)
      (centeredComplexEmbeddingPair d (OpenPartialHomeomorph.univBall c r)
        (continuous_complexUnivBall d c r) (injective_complexUnivBall d c r) v)
      (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d) = _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d := by
  rw [centeredComplexEmbeddingPair_relativeHomologyMap_eq]
  let L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    (r : ℂ) • ContinuousLinearMap.id ℂ (Fin d → ℂ)
  have hL : Function.Injective L := by
    intro w z hwz
    change (r : ℂ) • w = (r : ℂ) • z at hwz
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    exact (smul_right_injective _ hr') hwz
  let A := _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap d L
  have hA : A.det ≠ 0 := _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap_det_ne_zero d L hL
  have hAL : (A.mulVecLin.toContinuousLinearMap :
      (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = L :=
    ContinuousLinearMap.ext (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap_mulVec d L)
  apply _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance.Singular.relativeHomologyMap_complexDifferentiable_standardComplexLocalClass d A hA
  case hf0 => simp
  rw [hAL]
  simpa only [add_zero] using
    (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.hasFDerivAt_univBall_complex d c r hr).sub_const
      ((OpenPartialHomeomorph.univBall c r) 0)

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.CenteredComplexOrientation

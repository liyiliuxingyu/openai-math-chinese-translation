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
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance

/-!
# 坐标卡给出的局部类在可微过渡映射芽下的不变性

本文件将非线性局部映射度的计算转化为坐标卡比较定理。对于包含
同一点的两张复坐标卡，它们压缩后的逆坐标嵌入确定了
`ℂᵈ` 的一个开集间的部分同胚。若它在模型空间原点处的导数为单射
且是复线性的，则两张坐标卡给出的显式归一化局部同调类相同。

证明先构造重叠邻域，再利用点切除提升标准类，
最后用拓扑空间对映射之间的等式证明经由过渡映射
的分解。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology Filter Set Asymptotics

section
namespace Singular

variable {M : Type} [TopologicalSpace M]
variable (d : ℕ)

/-! ## 坐标卡径向压缩映射的复导数 -/

lemma hasFDerivAt_univUnitBall_formula_normed :
    HasFDerivAt (fun x : Fin d → ℂ ↦ (√(1 + ‖x‖ ^ 2))⁻¹ • x)
      (ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have ha : Tendsto (fun x : Fin d → ℂ ↦ (√(1 + ‖x‖ ^ 2))⁻¹) (nhds 0) (nhds 1) := by
    have hac : ContinuousAt (fun x : Fin d → ℂ ↦ (√(1 + ‖x‖ ^ 2))⁻¹) 0 := by
      apply ContinuousAt.inv₀
      · fun_prop
      · norm_num
    have hzero : (√(1 + ‖(0 : Fin d → ℂ)‖ ^ 2))⁻¹ = (1 : ℝ) := by norm_num
    change Tendsto (fun x : Fin d → ℂ ↦ (√(1 + ‖x‖ ^ 2))⁻¹) (nhds 0)
      (nhds ((√(1 + ‖(0 : Fin d → ℂ)‖ ^ 2))⁻¹)) at hac
    rw [hzero] at hac
    exact hac
  have hsmall : ∀ᶠ x : Fin d → ℂ in nhds 0,
      |(√(1 + ‖x‖ ^ (2 : ℕ)))⁻¹ - 1| < ε := by
    have hball := ha.eventually (Metric.ball_mem_nhds (1 : ℝ) hε)
    filter_upwards [hball] with x hx
    simpa only [Metric.mem_ball, Real.dist_eq] using hx
  filter_upwards [hsmall] with x hx
  norm_num
  calc
    ‖(√(1 + ‖x‖ ^ (2 : ℕ)))⁻¹ • x - x‖ =
        ‖((√(1 + ‖x‖ ^ (2 : ℕ)))⁻¹ - 1) • x‖ := by rw [sub_smul, one_smul]
    _ = |(√(1 + ‖x‖ ^ (2 : ℕ)))⁻¹ - 1| * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg x)

/-- 正半径的坐标卡径向压缩映射在模型空间原点处的导数为 `r · id`。
本陈述仅涉及原点处的复可微性。 -/
lemma hasFDerivAt_univBall_complex (c : Fin d → ℂ) (r : ℝ) (hr : 0 < r) :
    HasFDerivAt (OpenPartialHomeomorph.univBall c r :
      (Fin d → ℂ) → (Fin d → ℂ))
      ((r : ℂ) • ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 := by
  rw [OpenPartialHomeomorph.univBall, dite_eq_left hr]
  apply ((hasFDerivAt_univUnitBall_formula_normed d).const_smul (r : ℂ)).add_const c
    |>.congr_of_eventuallyEq
  filter_upwards [] with y
  change r • OpenPartialHomeomorph.univUnitBall y + c =
    (r : ℂ) • ((√(1 + ‖y‖ ^ 2))⁻¹ • y) + c
  rw [OpenPartialHomeomorph.univUnitBall_apply]
  all_goals rfl

/-- 复连续线性自映射在 Π 空间标准基下的矩阵。 -/
def complexMatrixOfContinuousLinearMap
    (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) : Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix' L.toLinearMap

@[simp]
lemma complexMatrixOfContinuousLinearMap_mulVec
    (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (v : Fin d → ℂ) :
    (complexMatrixOfContinuousLinearMap d L).mulVec v = L v :=
  LinearMap.toMatrix'_mulVec L.toLinearMap v

lemma complexMatrixOfContinuousLinearMap_det_ne_zero
    (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (hL : Function.Injective L) :
    (complexMatrixOfContinuousLinearMap d L).det ≠ 0 := by
  let A := complexMatrixOfContinuousLinearMap d L
  have hAinj : Function.Injective A.mulVec := by
    intro x y hxy
    apply hL
    simpa only [A, complexMatrixOfContinuousLinearMap_mulVec] using hxy
  have hAunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hAinj
  exact (A.isUnit_iff_isUnit_det.mp hAunit).ne_zero

/-- 用于定义 `localClassOfChart` 的两个压缩后的逆坐标嵌入
之间的坐标过渡映射。 -/
def compressedChartTransition
    (e e' : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ) :=
  (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e x hx).trans (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e' x hx').symm

@[simp]
lemma compressedChartTransition_zero
    (e e' : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    compressedChartTransition d e e' x hx hx' 0 = 0 := by
  change (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e' x hx').symm
    (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e x hx 0) = 0
  have hleft := (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e' x hx').left_inv
    (show 0 ∈ (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e' x hx').source by
      rw [_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding_source]
      trivial)
  simpa only [_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding_zero] using hleft

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance

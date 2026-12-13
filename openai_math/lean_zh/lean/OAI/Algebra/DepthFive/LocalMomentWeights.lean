import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 四路径迹展开中局部几何分布占据数矩的
归一化。缺失的微分占据数由局部多项式
恒等式处理，从而保留重复坐标的二阶矩，
避免将其当作独立矩的乘积。 -/

noncomputable section
open scoped BigOperators

namespace Problem335.LocalMomentWeights

/-- `isD` 表示差非零的配对。`same` 仅在
其互补配对中起作用，此时两个选定的坐标可能重合。 -/
def moment (isV isD same : Bool) (A B : ℝ) : ℝ :=
  if isV then
    if isD then A * (A + 1) else if same then 2 * A ^ 2 + A else A ^ 2
  else
    if isD then B * (B + 1) else if same then 2 * B ^ 2 + 3 * B + 1
      else (B + 1) ^ 2

/-- 某一层的一阶矩因子的平方。 -/
def scale (isV : Bool) (A B : ℝ) : ℝ :=
  if isV then A ^ 2 else (B + 1) ^ 2

/-- 除以一阶矩的平方后得到的精确局部权重。 -/
def weight (isV isD same : Bool) (alpha beta : ℝ) : ℝ :=
  if isV then
    if isD then alpha⁻¹ else 1 + if same then alpha⁻¹ else 0
  else
    if isD then beta else 1 + if same then beta else 0

lemma scale_pos (isV : Bool) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    0 < scale isV A B := by
  cases isV <;> simp only [scale, Bool.false_eq_true, ↓reduceIte] <;> positivity

lemma weight_nonneg (isV isD same : Bool) {alpha beta : ℝ}
    (ha : 0 < alpha) (hb : 0 ≤ beta) : 0 ≤ weight isV isD same alpha beta := by
  cases isV <;> cases isD <;> cases same <;> simp [weight] <;> positivity

/-- 重复坐标的几何分布二阶矩恰好给出附加项
`alpha⁻¹` 或 `beta`。 -/
theorem moment_eq_scale_mul_weight (isV isD same : Bool) {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) :
    moment isV isD same A B =
      scale isV A B * weight isV isD same (A / (A + 1)) (B / (B + 1)) := by
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hAp : A + 1 ≠ 0 := by linarith
  have hBp : B + 1 ≠ 0 := by linarith
  cases isV <;> cases isD <;> cases same <;>
    simp [moment, scale, weight] <;> field_simp <;> ring

lemma moment_div_scale (isV isD same : Bool) {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) :
    moment isV isD same A B / scale isV A B =
      weight isV isD same (A / (A + 1)) (B / (B + 1)) := by
  rw [moment_eq_scale_mul_weight _ _ _ hA hB]
  exact mul_div_cancel_left₀ _ (scale_pos isV hA hB).ne'

/-- 归一化后的均值与原来次数和基数之比一致。 -/
lemma mean_ratio {a v : ℝ} (hv : 0 < v) (ha : 0 ≤ a) :
    (a / v) / (a / v + 1) = a / (a + v) := by
  have hv0 : v ≠ 0 := ne_of_gt hv
  have hap : a + v ≠ 0 := by linarith
  field_simp

/-- 可从整个逐层乘积中提出逐点归一化因子。 -/
theorem prod_moment_eq {ι : Type*} (s : Finset ι)
    (isV isD same : ι → Bool) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    (∏ i ∈ s, moment (isV i) (isD i) (same i) A B) =
      (∏ i ∈ s, scale (isV i) A B) *
      ∏ i ∈ s, weight (isV i) (isD i) (same i) (A / (A + 1)) (B / (B + 1)) := by
  simp_rw [moment_eq_scale_mul_weight _ _ _ hA hB]
  exact Finset.prod_mul_distrib

/-- 局部归一化因子的乘积恰为 `mu^2`。 -/
theorem prod_scale_eq {ι : Type*} (s : Finset ι) (isV : ι → Bool) (A B : ℝ) :
    (∏ i ∈ s, scale (isV i) A B) =
      (A ^ (s.filter (fun i => isV i = true)).card *
        (B + 1) ^ (s.filter (fun i => isV i = false)).card) ^ 2 := by
  classical
  simp only [scale]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have hfilter : s.filter (fun i => ¬isV i = true) =
      s.filter (fun i => isV i = false) := by
    ext i
    cases isV i <;> simp
  rw [hfilter, mul_pow]
  congr 1 <;> rw [← pow_mul, ← pow_mul] <;> congr 1 <;> omega

/-- 给定四路径配对模式时局部权重的完整归一化。 -/
theorem prod_moment_eq_mu_sq_mul {ι : Type*} (s : Finset ι)
    (isV isD same : ι → Bool) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    (∏ i ∈ s, moment (isV i) (isD i) (same i) A B) =
      (A ^ (s.filter (fun i => isV i = true)).card *
        (B + 1) ^ (s.filter (fun i => isV i = false)).card) ^ 2 *
      ∏ i ∈ s, weight (isV i) (isD i) (same i) (A / (A + 1)) (B / (B + 1)) := by
  rw [prod_moment_eq s isV isD same hA hB, prod_scale_eq]

end Problem335.LocalMomentWeights

end

end OAI

import OAI.Algebra.DepthFive.IsolatedWeight
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335.WordLocalProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 归一化四路径矩上界中每一层的因子。
true 表示对角型，`A = alpha⁻¹`，`B = beta`，`x = n⁻¹`。 -/
def localFactor (V : Finset ι) (R : ι → ι → Prop) (A B x : ℝ)
    (w : ι → Bool) (i : ι) : ℝ :=
  if i ∈ V then
    if w i = true then A else 1 + A * x ^ (IsolatedWeight.falseNeighbors R w i).card
  else if w i = true then B else 1

lemma localFactor_eq_parts (V : Finset ι) (R : ι → ι → Prop) (A B x : ℝ)
    (w : ι → Bool) (i : ι) :
    localFactor V R A B x w i =
      (if i ∈ V.filter (fun j => w j = true) then A else 1) *
      (if i ∈ (Finset.univ \ V).filter (fun j => w j = true) then B else 1) *
      (if i ∈ V.filter (fun j => w j = false)
        then 1 + A * x ^ (IsolatedWeight.falseNeighbors R w i).card else 1) := by
  classical
  by_cases hi : i ∈ V <;> cases hw : w i <;> simp [localFactor, hi, hw]

/-- 按计数给出的字求和项恰为归一化局部因子的
乘积，其中包括普通型 V 层的重合因子。 -/
theorem weight_eq_local_product (edges : Finset (ι × ι)) (V : Finset ι)
    (R : ι → ι → Prop) (A B x : ℝ) (w : ι → Bool) :
    IsolatedWeight.weight edges V R A B x w =
      x ^ SwitchRestoration.switchCount edges w * ∏ i, localFactor V R A B x w i := by
  classical
  simp_rw [localFactor_eq_parts]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_const]
  simp only [IsolatedWeight.weight, IsolatedWeight.correction]
  ring

/-- 与原稿最初的参数相符的自然数幂倒数形式。 -/
theorem weight_eq_inverse_local_product (edges : Finset (ι × ι)) (V : Finset ι)
    (R : ι → ι → Prop) (a b d : ℝ) (w : ι → Bool) :
    IsolatedWeight.weight edges V R a⁻¹ b d⁻¹ w =
      (d ^ SwitchRestoration.switchCount edges w)⁻¹ *
        ∏ i, if i ∈ V then
          if w i = true then a⁻¹ else
            1 + a⁻¹ * (d ^ (IsolatedWeight.falseNeighbors R w i).card)⁻¹
        else if w i = true then b else 1 := by
  rw [weight_eq_local_product]
  simp only [localFactor, inv_pow]

lemma localFactor_nonneg (V : Finset ι) (R : ι → ι → Prop)
    {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (w : ι → Bool) (i : ι) : 0 ≤ localFactor V R A B x w i := by
  unfold localFactor
  split_ifs <;> positivity

/-- 在舍去 U 重合因子之前，普通型 U 层的权重可能为
`1+B`。布尔量 `coincides` 记录相应的相等事件。 -/
def momentLocalFactor (V : Finset ι) (R : ι → ι → Prop) (A B x : ℝ)
    (w coincides : ι → Bool) (i : ι) : ℝ :=
  if i ∈ V then localFactor V R A B x w i
  else if w i = true then B else if coincides i = true then 1 + B else 1

lemma momentLocalFactor_nonneg (V : Finset ι) (R : ι → ι → Prop)
    {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (w coincides : ι → Bool) (i : ι) :
    0 ≤ momentLocalFactor V R A B x w coincides i := by
  unfold momentLocalFactor
  split_ifs
  · exact localFactor_nonneg V R hA hB hx w i
  all_goals positivity

lemma momentLocalFactor_le (V : Finset ι) (R : ι → ι → Prop)
    {A B x : ℝ} (hB : 0 ≤ B) (w coincides : ι → Bool) (i : ι) :
    momentLocalFactor V R A B x w coincides i ≤
      localFactor V R A B x w i * (if i ∈ Finset.univ \ V then 1 + B else 1) := by
  classical
  by_cases hi : i ∈ V
  · simp [momentLocalFactor, hi]
  · cases hw : w i <;> cases hc : coincides i <;>
      simp [momentLocalFactor, localFactor, hi, hw, hc] <;> nlinarith

/-- U 重合的整体代价至多为 `(1+B)^|U|`，无须假设
各 U 层相互独立。 -/
theorem prod_momentLocalFactor_le (V : Finset ι) (R : ι → ι → Prop)
    {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (w coincides : ι → Bool) :
    (∏ i, momentLocalFactor V R A B x w coincides i) ≤
      (∏ i, localFactor V R A B x w i) * (1 + B) ^ (Finset.univ \ V).card := by
  classical
  have h := Finset.prod_le_prod₀
    (fun i (_ : i ∈ Finset.univ) => momentLocalFactor_nonneg V R hA hB hx w coincides i)
    (fun i (_ : i ∈ Finset.univ) => momentLocalFactor_le V R hB w coincides i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_const] using h


/-- 以切换次数加权的局部矩乘积由典范的字权重
与单个整体 U 重合因子控制。 -/
theorem switchWeighted_momentLocalFactor_le (edges : Finset (ι × ι))
    (V : Finset ι) (R : ι → ι → Prop) {A B x : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (w coincides : ι → Bool) :
    x ^ SwitchRestoration.switchCount edges w *
        (∏ i, momentLocalFactor V R A B x w coincides i) ≤
      (1 + B) ^ (Finset.univ \ V).card * IsolatedWeight.weight edges V R A B x w := by
  have h := mul_le_mul_of_nonneg_left
    (prod_momentLocalFactor_le V R hA hB hx w coincides)
    (pow_nonneg hx (SwitchRestoration.switchCount edges w))
  rw [weight_eq_local_product]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- 在矩的整体归约中，即使所有 U 重合事件共同依赖于整个字，
也可以将它们全部舍去。 -/
theorem sum_switchWeighted_momentLocalFactor_le (edges : Finset (ι × ι))
    (V : Finset ι) (R : ι → ι → Prop) {A B x : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (coincides : (ι → Bool) → ι → Bool) :
    (∑ w : ι → Bool, x ^ SwitchRestoration.switchCount edges w *
      (∏ i, momentLocalFactor V R A B x w (coincides w) i)) ≤
      (1 + B) ^ (Finset.univ \ V).card *
        ∑ w : ι → Bool, IsolatedWeight.weight edges V R A B x w := by
  classical
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun w _ =>
    switchWeighted_momentLocalFactor_le edges V R hA hB hx w (coincides w))

end Problem335.WordLocalProduct

end

end OAI

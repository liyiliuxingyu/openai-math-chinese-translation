import OAI.Algebra.DepthFive.OccupationSum
import OAI.Algebra.DepthFive.OccupationComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335

/-- 多元下降阶乘基下的有限展开式。 -/
def factorialExpansionValue {ι J : Type*} [Fintype ι]
    (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ) (M : ι →₀ ℕ) : ℝ :=
  ∑ j ∈ s, c j * ∏ i, ((M i).descFactorial (d j i) : ℝ)

/-- 对应的乘积几何分布的阶乘矩表达式。 -/
def geometricExpansionValue {ι J : Type*} [Fintype ι]
    (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ) (G : ℝ) : ℝ :=
  ∑ j ∈ s, (c j * ∏ i, (d j i).factorial : ℝ) * G ^ (∑ i, d j i)

/-- 在有限弱有序分拆空间上按均匀分布取平均。 -/
def compositionExpansionMean {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ) (t : ℕ) : ℝ :=
  (∑ M ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) t,
      factorialExpansionValue s c d M) /
    (Finset.finsuppAntidiag (Finset.univ : Finset ι) t).card

/-- 线性性与占据数阶乘矩的精确恒等式。 -/
theorem compositionExpansionMean_eq {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ) (t : ℕ) :
    compositionExpansionMean s c d t =
      ∑ j ∈ s, (c j * ∏ i, (d j i).factorial : ℝ) *
        ((t.descFactorial (∑ i, d j i) : ℝ) /
          ((Fintype.card ι).ascFactorial (∑ i, d j i) : ℝ)) := by
  unfold compositionExpansionMean factorialExpansionValue
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum, mul_div_assoc, occupation_factorial_moment]
  push_cast
  ring

/-- 与几何分布的上界比较，涵盖总占据数为零及任意阶数的情形。 -/
theorem compositionExpansionMean_le_geometric {ι J : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ)
    (t : ℕ) (hc : ∀ j ∈ s, 0 ≤ c j) :
    compositionExpansionMean s c d t ≤
      geometricExpansionValue s c d ((t : ℝ) / Fintype.card ι) := by
  rw [compositionExpansionMean_eq]
  apply weighted_factorialMoment_sum_le s _ _ Fintype.card_pos
  intro j hj
  exact mul_nonneg (hc j hj) (by positivity)

/-- 与几何分布的下界比较仅依赖于总阶数的一致上界。 -/
theorem exp_mul_geometric_le_compositionExpansionMean {ι J : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ)
    {t H : ℕ} (ht : 0 < t) (hH : 2 * H ≤ t) (hc : ∀ j ∈ s, 0 ≤ c j)
    (hd : ∀ j ∈ s, ∑ i, d j i ≤ H) :
    Real.exp (-(H : ℝ) ^ 2 / t - (H : ℝ) ^ 2 / (2 * Fintype.card ι)) *
      geometricExpansionValue s c d ((t : ℝ) / Fintype.card ι) ≤
        compositionExpansionMean s c d t := by
  rw [compositionExpansionMean_eq]
  apply exp_mul_weighted_mean_sum_le s _ _ ht Fintype.card_pos hH _ hd
  intro j hj
  exact mul_nonneg (hc j hj) (by positivity)

/-- 对具有公共项指标的两组独立弱有序分拆取均匀平均。 -/
def twoGroupCompositionExpansionMean {ι κ J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (s : Finset J) (c : J → ℝ)
    (d : J → ι → ℕ) (e : J → κ → ℕ) (a b : ℕ) : ℝ :=
  (∑ M ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) a,
    compositionExpansionMean s
      (fun j => c j * ∏ i, ((M i).descFactorial (d j i) : ℝ)) e b) /
    (Finset.finsuppAntidiag (Finset.univ : Finset ι) a).card

/-- 两组变量的阶乘展开式对应的乘积几何分布表达式。 -/
def twoGroupGeometricExpansionValue {ι κ J : Type*} [Fintype ι] [Fintype κ]
    (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ) (e : J → κ → ℕ)
    (A B : ℝ) : ℝ :=
  ∑ j ∈ s, (c j * (∏ i, (d j i).factorial : ℝ) * (∏ i, (e j i).factorial : ℝ)) *
    (A ^ (∑ i, d j i) * B ^ (∑ i, e j i))

theorem twoGroupCompositionExpansionMean_eq {ι κ J : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ) (e : J → κ → ℕ) (a b : ℕ) :
    twoGroupCompositionExpansionMean s c d e a b =
      ∑ j ∈ s, (c j * (∏ i, (d j i).factorial : ℝ) * (∏ i, (e j i).factorial : ℝ)) *
        (((a.descFactorial (∑ i, d j i) : ℝ) /
          ((Fintype.card ι).ascFactorial (∑ i, d j i) : ℝ)) *
         ((b.descFactorial (∑ i, e j i) : ℝ) /
          ((Fintype.card κ).ascFactorial (∑ i, e j i) : ℝ))) := by
  unfold twoGroupCompositionExpansionMean
  simp_rw [compositionExpansionMean_eq]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = (c j * (∏ i, (e j i).factorial : ℝ) *
          ((b.descFactorial (∑ i, e j i) : ℝ) /
            ((Fintype.card κ).ascFactorial (∑ i, e j i) : ℝ))) *
        ((∑ M ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) a,
          ∏ i, ((M i).descFactorial (d j i) : ℝ)) /
            (Finset.finsuppAntidiag (Finset.univ : Finset ι) a).card) := by
      simp only [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M hM
      push_cast
      ring
    _ = _ := by
      rw [occupation_factorial_moment]
      ring

/-- 两组变量的非负展开式在实际占据数分布下的上界比较。 -/
theorem twoGroupCompositionExpansionMean_le_geometric {ι κ J : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ) (e : J → κ → ℕ) (a b : ℕ)
    (hc : ∀ j ∈ s, 0 ≤ c j) :
    twoGroupCompositionExpansionMean s c d e a b ≤
      twoGroupGeometricExpansionValue s c d e
        ((a : ℝ) / Fintype.card ι) ((b : ℝ) / Fintype.card κ) := by
  rw [twoGroupCompositionExpansionMean_eq]
  apply weighted_two_group_factorialMoment_sum_le s _ _ _
    Fintype.card_pos Fintype.card_pos
  intro j hj
  exact mul_nonneg (mul_nonneg (hc j hj) (by positivity)) (by positivity)

/-- 两组变量的非负展开式在实际占据数分布下的一致下界比较。 -/
theorem exp_mul_geometric_le_twoGroupCompositionExpansionMean {ι κ J : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (s : Finset J) (c : J → ℝ) (d : J → ι → ℕ) (e : J → κ → ℕ)
    {a b H J₀ : ℕ} (ha : 0 < a) (hb : 0 < b) (hH : 2 * H ≤ a) (hJ : 2 * J₀ ≤ b)
    (hc : ∀ j ∈ s, 0 ≤ c j) (hd : ∀ j ∈ s, ∑ i, d j i ≤ H)
    (he : ∀ j ∈ s, ∑ i, e j i ≤ J₀) :
    Real.exp ((-(H : ℝ) ^ 2 / a - (H : ℝ) ^ 2 / (2 * Fintype.card ι)) +
        (-(J₀ : ℝ) ^ 2 / b - (J₀ : ℝ) ^ 2 / (2 * Fintype.card κ))) *
      twoGroupGeometricExpansionValue s c d e
        ((a : ℝ) / Fintype.card ι) ((b : ℝ) / Fintype.card κ) ≤
      twoGroupCompositionExpansionMean s c d e a b := by
  rw [twoGroupCompositionExpansionMean_eq]
  apply exp_mul_weighted_two_group_mean_sum_le s _ _ _
    ha Fintype.card_pos hb Fintype.card_pos hH hJ _ hd he
  intro j hj
  exact mul_nonneg (mul_nonneg (hc j hj) (by positivity)) (by positivity)

end Problem335

end

end OAI

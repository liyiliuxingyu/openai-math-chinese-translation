import OAI.Algebra.DepthFive.BidegreeAverages
import OAI.Algebra.DepthFive.FirstOccupationMoment
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335.BidegreeAverages

/-- 弱有序分拆的函数表示与占用数矩所用的有限
`finsuppAntidiag` 表示逐坐标一致。 -/
def compositionAntidiagEquiv (σ : Type*) [Fintype σ] [DecidableEq σ] (a : ℕ) :
    Composition σ a ≃ (Finset.finsuppAntidiag (Finset.univ : Finset σ) a) := by
  refine Finsupp.equivFunOnFinite.symm.subtypeEquiv ?_
  intro d
  simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
  rfl

@[simp] theorem compositionAntidiagEquiv_apply (σ : Type*)
    [Fintype σ] [DecidableEq σ] (a : ℕ) (d : Composition σ a) (i : σ) :
    (compositionAntidiagEquiv σ a d).val i = d.val i := rfl

/-- 将对函数形式的有序分拆求和改写为对典范占用数有限集求和。 -/
theorem sum_compositions_eq_antidiag {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a : ℕ) (f : (σ → ℕ) → ℝ) :
    (∑' d : Composition σ a, f d.val) =
      ∑ M ∈ Finset.finsuppAntidiag (Finset.univ : Finset σ) a, f M := by
  calc
    _ = ∑' M : (Finset.finsuppAntidiag (Finset.univ : Finset σ) a), f M.val :=
      (compositionAntidiagEquiv σ a).tsum_eq (fun M => f M.val)
    _ = _ := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort _ (fun M : σ →₀ ℕ => f M)

/-- 对同一指标等价作相应的分母换算。 -/
theorem card_compositions_eq_antidiag {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a : ℕ) :
    Nat.card (Composition σ a) =
      (Finset.finsuppAntidiag (Finset.univ : Finset σ) a).card := by
  rw [Nat.card_congr (compositionAntidiagEquiv σ a), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- 函数形式的有序分拆上的平均恰等于典范占用数平均。 -/
theorem composition_average_eq_occupationAverage {σ : Type*}
    [Fintype σ] [DecidableEq σ] (a : ℕ) (f : (σ → ℕ) → ℝ) :
    (∑' d : Composition σ a, f d.val) / (Nat.card (Composition σ a) : ℝ) =
      occupationAverage a (fun M : σ →₀ ℕ => f M) := by
  rw [sum_compositions_eq_antidiag, card_compositions_eq_antidiag]
  rfl

/-- 直接用典范占用数平均接口表述实际双次数定义域上的
平均。这将 Fock 空间及矩阵的源指标同一阶矩和
二阶矩不等式联系起来。 -/
theorem bidegree_average_eq_occupationAverage {σ : Type*} [Fintype σ] [DecidableEq σ]
    (isV : σ → Bool) (a b : ℕ)
    (f : ({x // isV x = true} → ℕ) → ℝ)
    (g : ({x // ¬ isV x = true} → ℕ) → ℝ) :
    (∑' d : Index isV a b,
      f (fun x => d.val x) * g (fun x => d.val x)) /
      (Nat.card (Index isV a b) : ℝ) =
      occupationAverage a (fun M : {x // isV x = true} →₀ ℕ => f M) *
        occupationAverage b (fun M : {x // ¬ isV x = true} →₀ ℕ => g M) := by
  classical
  rw [average_split, composition_average_eq_occupationAverage,
    composition_average_eq_occupationAverage]

/-- 上述对应关系以矩阵指标作有限求和的版本。 -/
theorem bidegree_average_eq_occupationAverage_fintype {σ : Type*}
    [Fintype σ] [DecidableEq σ] (isV : σ → Bool) (a b : ℕ)
    [Fintype (Index isV a b)]
    (f : ({x // isV x = true} → ℕ) → ℝ)
    (g : ({x // ¬ isV x = true} → ℕ) → ℝ) :
    (∑ d : Index isV a b,
      f (fun x => d.val x) * g (fun x => d.val x)) /
      (Fintype.card (Index isV a b) : ℝ) =
      occupationAverage a (fun M : {x // isV x = true} →₀ ℕ => f M) *
        occupationAverage b (fun M : {x // ¬ isV x = true} →₀ ℕ => g M) := by
  simpa only [tsum_fintype, Nat.card_eq_fintype_card] using
    bidegree_average_eq_occupationAverage isV a b f g

/-- 直接在实际的双次数源指数集上给出一阶占用数矩下界，
无须转到由有序分拆有限集组成的辅助笛卡尔积上。 -/
theorem bidegree_first_moment_lower {σ : Type*} [Fintype σ] [DecidableEq σ]
    (isV : σ → Bool) (a b : ℕ)
    [Fintype (Index isV a b)]
    [Nonempty {x // isV x = true}] [Nonempty {x // ¬ isV x = true}]
    (s : Finset {x // isV x = true}) (z : Finset {x // ¬ isV x = true})
    (ha : 0 < a) (hb : 0 < b) (hs : 2 * s.card ≤ a) (hz : 2 * z.card ≤ b) :
    Real.exp ((-(s.card : ℝ) ^ 2 / a -
        (s.card : ℝ) ^ 2 / (2 * Fintype.card {x // isV x = true})) +
      (-(z.card : ℝ) ^ 2 / b -
        (z.card : ℝ) ^ 2 / (2 * Fintype.card {x // ¬ isV x = true}))) *
      (((a : ℝ) / Fintype.card {x // isV x = true}) ^ s.card *
        (1 + (b : ℝ) / Fintype.card {x // ¬ isV x = true}) ^ z.card) ≤
      (∑ d : Index isV a b,
        (∏ i ∈ s, (d.val i : ℝ)) * (∏ i ∈ z, ((d.val i : ℝ) + 1))) /
        (Fintype.card (Index isV a b) : ℝ) := by
  rw [bidegree_average_eq_occupationAverage_fintype isV a b
    (fun M => ∏ i ∈ s, (M i : ℝ))
    (fun M => ∏ i ∈ z, ((M i : ℝ) + 1))]
  have h := occupation_first_moment_lower a b s z ha hb hs hz
  rw [occupationAverage_tensor] at h
  exact h

end Problem335.BidegreeAverages

end

end OAI

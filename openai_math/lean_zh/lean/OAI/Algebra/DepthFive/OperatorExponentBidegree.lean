import OAI.Algebra.DepthFive.OperatorMonomials
import OAI.Algebra.DepthFive.OperatorRank
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 混合单项式算子产生的自然数指数的次数与有效性。 -/

noncomputable section

namespace Problem335

variable {σ : Type*}

/-- 仅保留微分变量时，所得次数恰为双次数的第一分量。 -/
theorem bidegreeWeight_derivExponent (isV : σ → Bool) (d : σ →₀ ℕ) :
    Finsupp.weight (bidegreeWeight isV) (derivExponent isV d) =
      ((Finsupp.weight (bidegreeWeight isV) d).1, 0) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp [derivExponent, Finsupp.filter_zero]; rfl
  | add d e hd he =>
    simp only [derivExponent, Finsupp.filter_add, map_add] at *
    rw [hd, he]
    rfl
  | single i r =>
    cases hi : isV i with
    | false =>
      simp [derivExponent, Finsupp.weight_single, bidegreeWeight, hi]
      rfl
    | true => simp [derivExponent, Finsupp.weight_single, bidegreeWeight, hi]

/-- 仅保留乘法变量时，所得次数恰为双次数的第二分量。 -/
theorem bidegreeWeight_mulExponent (isV : σ → Bool) (d : σ →₀ ℕ) :
    Finsupp.weight (bidegreeWeight isV) (mulExponent isV d) =
      (0, (Finsupp.weight (bidegreeWeight isV) d).2) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp [mulExponent, Finsupp.filter_zero]; rfl
  | add d e hd he =>
    simp only [mulExponent, Finsupp.filter_add, map_add] at *
    rw [hd, he]
    rfl
  | single i r =>
    cases hi : isV i with
    | false => simp [mulExponent, Finsupp.weight_single, bidegreeWeight, hi]
    | true =>
      simp [mulExponent, Finsupp.weight_single, bidegreeWeight, hi]
      rfl

/-- 各变量的指数都足以完成相应的微分时，总次数也足以完成全部微分。 -/
theorem bidegree_le_of_derivExponent_le (isV : σ → Bool) (d e : σ →₀ ℕ)
    {k m a b : ℕ} (hd : Finsupp.weight (bidegreeWeight isV) d = (k,m))
    (he : Finsupp.weight (bidegreeWeight isV) e = (a,b))
    (hle : derivExponent isV d ≤ e) : k ≤ a := by
  have hsplit := congrArg (Finsupp.weight (bidegreeWeight isV))
    (tsub_add_cancel_of_le hle)
  rw [map_add, bidegreeWeight_derivExponent, hd, he] at hsplit
  have hfst := congrArg Prod.fst hsplit
  dsimp at hfst
  omega

/-- 有效的单项式作用所得的自然数指数恰好落在所需的
有限双次数纤维中，无需对系数域作任何假设。 -/
theorem bidegreeWeight_operator_target (isV : σ → Bool) (d e : σ →₀ ℕ)
    {k m a b : ℕ} (hd : Finsupp.weight (bidegreeWeight isV) d = (k,m))
    (he : Finsupp.weight (bidegreeWeight isV) e = (a,b))
    (hle : derivExponent isV d ≤ e) :
    Finsupp.weight (bidegreeWeight isV)
      (e - derivExponent isV d + mulExponent isV d) = (a-k,b+m) := by
  have hsplit := congrArg (Finsupp.weight (bidegreeWeight isV))
    (tsub_add_cancel_of_le hle)
  rw [map_add, bidegreeWeight_derivExponent, hd, he] at hsplit
  have hf := congrArg Prod.fst hsplit
  have hs := congrArg Prod.snd hsplit
  rw [map_add, bidegreeWeight_mulExponent, hd]
  apply Prod.ext <;> dsimp at * <;> omega

end Problem335

end

end OAI

import OAI.Algebra.DepthFive.BidegreeBridge
import OAI.Algebra.DepthFive.FiniteOperator
import OAI.Algebra.DepthFive.IntermediateFactorization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 乘积界和迹界所用的有限源空间接口相等。 -/
noncomputable section

namespace Problem335

variable {σ K : Type*} [Field K]

/-- 两种可独立使用且只涉及源空间的构造定义了同一线性映射族。 -/
theorem sourceMixedOperator_eq_rawOperatorFamily (side : σ → Bool) (a b : ℕ) :
    sourceMixedOperator (K := K) side a b = rawOperatorFamily side a b := by
  ext q p
  rfl

/-- 典范秩等于配对投影仅就源空间定义的秩。 -/
theorem bidegreeRank_eq_source_measure (side : σ → Bool) (a b k m : ℕ)
    (q : MvPolynomial σ K) :
    bidegreeRank side a b k m q =
      RankMeasure.measure (sourceMixedOperator side a b) (bidegreeComponent side k m q) := by
  rw [sourceMixedOperator_eq_rawOperatorFamily]
  rfl

/-- 当定义算子的多项式齐次时，仅用指示函数投影就足够了。 -/
theorem bidegreeRank_eq_source_component (side : σ → Bool) (a b k m : ℕ)
    {q : MvPolynomial σ K} (hq : q.IsHomogeneous (k + m)) :
    bidegreeRank side a b k m q =
      RankMeasure.measure (sourceMixedOperator side a b) (Bidegree.component side k q) := by
  rw [bidegreeRank_eq_source_measure, bidegreeComponent_eq_component side k m hq]

/-- 有限矩阵的矩估计所用的秩等于仅就源空间定义的秩。 -/
theorem finiteMixedOperator_rank_eq_source_measure (side : σ → Bool) (a b k m : ℕ)
    (q : MvPolynomial σ K) :
    RankMeasure.mapRank (finiteMixedOperator side a b k m q) =
      RankMeasure.measure (sourceMixedOperator side a b) (bidegreeComponent side k m q) := by
  rw [finiteMixedOperator_rank, bidegreeRank_eq_source_measure]

/-- 当投影多余时，无需转换定义算子的多项式。 -/
theorem finiteMixedOperator_rank_eq_source_of_mem (side : σ → Bool) (a b k m : ℕ)
    {q : MvPolynomial σ K} (hq : q ∈ bidegreeSubmodule side k m) :
    RankMeasure.mapRank (finiteMixedOperator side a b k m q) =
      RankMeasure.mapRank (sourceMixedOperator side a b q) := by
  rw [finiteMixedOperator_rank_eq_source_measure, bidegreeComponent_eq_self hq]
  rfl

end Problem335

end

end OAI

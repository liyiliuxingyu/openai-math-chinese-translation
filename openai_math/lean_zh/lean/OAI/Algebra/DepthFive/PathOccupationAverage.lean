import OAI.Algebra.DepthFive.PathOccupationGroups
import OAI.Algebra.DepthFive.BidegreeOccupationSum
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators
namespace Problem335

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (side : σ → Bool) (a b : ℕ)
variable
  [Fintype {d : σ →₀ ℕ // Finsupp.weight (bidegreeWeight side) d = (a, b)}]
  [Fintype {d : {i // side i = true} → ℕ // ∑ i, d i = a}]
  [Fintype {d : {i // ¬side i = true} → ℕ // ∑ i, d i = b}]

/-- 用相互独立的微分占据数空间和乘法占据数空间表示
无平方因子 Fock 路径在源指标上的精确和。 -/
theorem sum_pathAmplitude_sq_split (p : List σ) (hp : p.Nodup) :
    (∑ d : {d : σ →₀ ℕ // Finsupp.weight (bidegreeWeight side) d = (a, b)},
      ((p.map (occupationAmplitude side d.val)).prod) ^ 2) =
    (∑ d : {d : {i // side i = true} → ℕ // ∑ i, d i = a},
      ∏ i ∈ selectedPathCoordinates side p true, (d.val i : ℝ)) *
    (∑ d : {d : {i // ¬side i = true} → ℕ // ∑ i, d i = b},
      ∏ i ∈ complementaryPathCoordinates side p, ((d.val i : ℝ) + 1)) := by
  simp_rw [pathAmplitude_sq_split_complement side p hp]
  exact sum_bidegree_occupation_products side a b _ _

/-- 归一化振幅平方等于两组无平方因子的占据数乘积在均匀分布下的
均值之积，其中计入了所有未起作用的环境坐标。 -/
theorem mean_pathAmplitude_sq_split (p : List σ) (hp : p.Nodup) :
    (∑ d : {d : σ →₀ ℕ // Finsupp.weight (bidegreeWeight side) d = (a, b)},
      ((p.map (occupationAmplitude side d.val)).prod) ^ 2) /
      Fintype.card {d : σ →₀ ℕ // Finsupp.weight (bidegreeWeight side) d = (a, b)} =
    ((∑ d : {d : {i // side i = true} → ℕ // ∑ i, d i = a},
      ∏ i ∈ selectedPathCoordinates side p true, (d.val i : ℝ)) /
      Fintype.card {d : {i // side i = true} → ℕ // ∑ i, d i = a}) *
    ((∑ d : {d : {i // ¬side i = true} → ℕ // ∑ i, d i = b},
      ∏ i ∈ complementaryPathCoordinates side p, ((d.val i : ℝ) + 1)) /
      Fintype.card {d : {i // ¬side i = true} → ℕ // ∑ i, d i = b}) := by
  simp_rw [pathAmplitude_sq_split_complement side p hp]
  exact mean_bidegree_occupation_products side a b _ _

end Problem335

end

end OAI

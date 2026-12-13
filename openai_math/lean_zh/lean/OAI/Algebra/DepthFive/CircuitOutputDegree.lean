import OAI.Algebra.DepthFive.Homogeneity
import OAI.Algebra.DepthFive.ImmDegree
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem335

/-- 非零的 IMM 输出迫使所指定的语法输出次数等于层数。 -/
theorem outputDegree_eq_of_circuitValue_eq_imm {K : Type*} [CommSemiring K]
    [Nontrivial K] {n : ℕ} (hn : 0 < n) (c : Depth5Circuit K n)
    (hc : circuitValue c = imm K n) : c.outputDegree = n := by
  have hh := circuitValue_isHomogeneous c
  rw [hc] at hh
  exact hh.inj_right (imm_isHomogeneous K n) (imm_ne_zero K n hn)

/-- 对 IMM 电路输出有贡献的每个上层乘积的形式次数均为 `n`。 -/
theorem upper_degree_eq_of_circuitValue_eq_imm {K : Type*} [CommSemiring K]
    [Nontrivial K] {n : ℕ} (hn : 0 < n) (c : Depth5Circuit K n)
    (hc : circuitValue c = imm K n) (entry : K × Fin c.upperCount)
    (he : entry ∈ c.outputInputs) :
    ((c.upperInputs entry.2).map c.middleDegree).sum = n := by
  rw [c.outputHomogeneous entry he, outputDegree_eq_of_circuitValue_eq_imm hn c hc]

/-- 空的输出和不能计算非零的 IMM 多项式。 -/
theorem outputInputs_ne_nil_of_circuitValue_eq_imm {K : Type*} [CommSemiring K]
    [Nontrivial K] {n : ℕ} (hn : 0 < n) (c : Depth5Circuit K n)
    (hc : circuitValue c = imm K n) : c.outputInputs ≠ [] := by
  intro he
  have hdeg := c.outputEmpty he
  rw [outputDegree_eq_of_circuitValue_eq_imm hn c hc] at hdeg
  omega

end Problem335

end

end OAI

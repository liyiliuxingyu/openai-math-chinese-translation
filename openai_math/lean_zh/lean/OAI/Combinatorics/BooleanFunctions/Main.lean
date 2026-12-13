import OAI.Combinatorics.BooleanFunctions.Amplification
import OAI.Combinatorics.BooleanFunctions.Readout
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

open scoped BigOperators

noncomputable section

namespace SquareRootDegree

/-- 每个阶段及最终的符号读出都只使用有限多个实际的布尔输入。 -/
theorem signed_violations : SignedViolations := by
  intro C hC
  obtain ⟨F,hF⟩ := Amplification.exists_large_ratio ((C/ReadoutCLT.constant)^2)
  exact Observations.violation_of_observation F.map F.cost F.cost_pos F.cell_le
    F.variance_pos C hC hF

/-- 采用通常的实傅里叶次数和布尔立方体上的均匀平均时，违反相应不等式的幅度无界。 -/
theorem main : SignedViolations ∧ ¬ BddAbove AbsoluteRatios := by
  exact ⟨signed_violations,absolute_unbounded_of_signed signed_violations⟩

end SquareRootDegree

end

end OAI

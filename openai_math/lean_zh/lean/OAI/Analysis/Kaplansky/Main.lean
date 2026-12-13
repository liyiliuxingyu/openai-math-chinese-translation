import OAI.Analysis.Cuntz.Quasitrace
import OAI.Analysis.Kaplansky.ActualAlgebra
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 具体的 M48 代数上存在归一化的二拟迹，且存在一对固定的正压缩元，使得对所有此类拟迹，实部偏差均至少为 1/144。 -/

section

noncomputable section
namespace Kaplansky

theorem actual_normalizedTwoQuasitrace_exists :
    ∃ τ : OneQuasitrace ActualDefectAlgebra, τ.Normalized ∧ τ.IsTwo :=
  actualCuntzDimensionState.normalizedTwoQuasitrace_exists

theorem kaplansky_quasitrace_counterexample : MainTarget :=
  mainTarget_of_actualDefectQuasitrace actual_normalizedTwoQuasitrace_exists

end Kaplansky

end
end

end OAI

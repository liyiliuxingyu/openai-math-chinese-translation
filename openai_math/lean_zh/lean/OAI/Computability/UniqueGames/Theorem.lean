import OAI.Computability.UniqueGames.Decoding.MatrixGapFromInverseLemmas
import OAI.Computability.UniqueGames.Reduction.FromMatrixGap
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

section

namespace UniqueGamesTheorem.Theorem

theorem exists_binaryGapReduction (ε δ : ℝ)
    (hε : 0 < ε) (_hεhalf : ε < 1 / 2)
    (hδ : 0 < δ) (_hδhalf : δ < 1 / 2) :
    Nonempty (Explicit.MachineOutputContract.BinaryGapReduction ε δ) := by
  obtain ⟨P⟩ := ParameterSelection.exists_outerParameters ε δ hε hδ
  obtain ⟨M⟩ := Decoder.MatrixGap.exists_parameters P.pStar P.pStar_pos
  exact ⟨FromMatrixGap.reduction P M⟩

end UniqueGamesTheorem.Theorem

namespace UniqueGamesTheorem


/-- 对于 `(0, 1/2)` 内任意一对固定误差，二进制编码的 3SAT 可在多项式时间内
归约到完备性至少为 `1 - ε`、可靠性至多为 `δ` 的平移型唯一博弈问题。
字母表和机器只依赖于这两个误差。 -/
theorem theorem11 (ε δ : ℝ)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
    Nonempty (Explicit.MachineOutputContract.BinaryGapReduction ε δ) :=
  Theorem.exists_binaryGapReduction ε δ hε hεhalf hδ hδhalf

end UniqueGamesTheorem

end

end OAI

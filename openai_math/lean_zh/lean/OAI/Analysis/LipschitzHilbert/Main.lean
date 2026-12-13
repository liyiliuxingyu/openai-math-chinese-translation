import OAI.Analysis.LipschitzHilbert.OneInputMain
import OAI.Analysis.LipschitzHilbert.Geometry.LaceyLiProof
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 《沿 Lipschitz 方向的Hilbert 变换一致估计》
（2026 年九月 25 日）的主要结果。取与 Lipschitz 常数的倒数
相应的截断尺度时，这些估计对同时依赖两个坐标的 Lipschitz
单位向量场一致成立。 -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace LipschitzHilbert

/-- 在某个绝对常数给定的小尺度上，给出硬截断的一致估计、对称主值本身的
结论、弱 (2,2) 型估计以及在 L2 上的有界延拓。 -/
theorem main :
    ∃ a : ℝ, a∈Ioo 0 (1/2) ∧ ∃ C : ℝ≥0, 0<C ∧ ShortHilbertConclusion a C :=
  main_of_laceyLi_input laceyLiInput_proved

/-- 以 Lipschitz 常数的倒数为尺度的表述，对所有内截断
和所有 Lipschitz 单位向量场一致成立。 -/
theorem uniform_truncation :
    ∃ C : ℝ, 0<C ∧ ∀ K : ℝ≥0, 0<K → ∀ epsilon R : ℝ,
      0<epsilon → epsilon≤R → R≤1/(1000000*(K:ℝ)) →
      ∀ v : Plane → Plane, LipschitzWith K v → (∀ x, ‖v x‖=1) →
      ∀ f : SchwartzMap Plane ℂ,
        eLpNorm (shortTransform v epsilon R f) 2 volume≤ENNReal.ofReal (C*‖f.toLp 2 volume‖) :=
  uniform_truncation_of_laceyLi_input laceyLiInput_proved

end LipschitzHilbert

end

end OAI

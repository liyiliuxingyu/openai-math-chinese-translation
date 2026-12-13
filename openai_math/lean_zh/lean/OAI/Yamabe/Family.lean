module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib
public import OAI.Yamabe.Invariant
import OAI.Yamabe.UniformBounds
import OAI.Yamabe.DiffeomorphismClasses

open scoped Manifold ContDiff

namespace OAI.Yamabe

/-- 存在无穷多个两两不微分同胚、具有非标准光滑结构的四维球面，以及一个共同常数
`c > 0`，使每个球面上的每个光滑度量都满足 `‖R⁻‖₂ ≥ c`，
且每个球面的 Yamabe 不变量均属于区间 `[-8√2π, -c]`。 -/
public theorem family :
  ∃ c : ℝ, 0 < c ∧
  ∃ (X : ℕ → Type)
    (_ : ∀ i, TopologicalSpace (X i))
    (_ : ∀ i, ChartedSpace Coord4 (X i))
    (_ : ∀ i, IsManifold (𝓡 4) ∞ (X i))
    (_ : ∀ i, MeasurableSpace (X i))
    (_ : ∀ i, BorelSpace (X i)),
    (∀ i, ExoticFourSphere (X i) ∧ YamabeBounds (X i) c) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₘ⟮𝓡 4, 𝓡 4⟯ X j) := by
  obtain ⟨c, pos, all⟩ := uniform_yamabe_bounds
  obtain ⟨f, _, _, distinct⟩ := exists_pairwise_nondiffeomorphic_subsequence
  exact ⟨c, pos, fun i ↦ Surgery.filling (f i),
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun i ↦ ⟨(filling_is_calibrated_and_exotic (f i)).2.2, all (f i)⟩, distinct⟩

end OAI.Yamabe

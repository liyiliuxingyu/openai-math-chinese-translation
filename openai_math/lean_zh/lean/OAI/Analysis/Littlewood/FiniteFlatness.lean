import OAI.Analysis.Littlewood.MinimizingFamily
import OAI.MeasureTheory.Integral.BoundedMoments
import OAI.Analysis.Littlewood.Main
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 覆盖所有长度的同一实符号序列族在各有限正实数阶幂矩意义下的平坦性。 -/
namespace AsymptoticallyMinimalLittlewoodFiniteFlatness

open MeasureTheory
open scoped BigOperators Topology

/-- 覆盖所有长度的同一实符号序列族同时适用于每个有限正实指数。 -/
theorem main : MainStatement := by
  have hmain : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ ε : Fin N → ℝ, IsRealSigning ε ∧
        ∀ z : ℂ, ‖z‖ = 1 → ‖littlewoodValue ε z‖ ≤ (1 + η) * Real.sqrt N := by
    change AsymptoticallyMinimalLittlewood.MainStatement
    exact AsymptoticallyMinimalLittlewood.main
  refine ⟨chosenSigns, chosenSigns_signing, ?_⟩
  intro p hp
  have h := LittlewoodFiniteFlatness.tendsto_integral_abs_sub_one_rpow
    μ normalized normalized_measurable normalized_nonneg
    (normalized_eventually_le_two hmain) (normalized_error_sq_tendsto hmain) p hp
  simpa only [normalized, circlePolynomial_apply, μ, Real.rpow_eq_pow] using h

end AsymptoticallyMinimalLittlewoodFiniteFlatness

end OAI

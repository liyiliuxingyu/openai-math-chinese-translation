import OAI.Algebra.DepthFive.ComplexEmbedding
import OAI.Algebra.DepthFive.CoefficientMap
import OAI.Algebra.DepthFive.ImmMap
import OAI.Algebra.DepthFive.CoefficientDescent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
universe u

namespace Problem335

/-- 可数零特征域上的电路可以在
`ℂ` 上实现，且门数和 IMM 恒等式完全不变。 -/
theorem exists_complex_circuit_of_countable {K : Type u} [Field K] [CharZero K]
    [Countable K] {n : ℕ} (c : Depth5Circuit K n)
    (hc : circuitValue c = imm K n) :
    ∃ d : Depth5Circuit ℂ n, circuitValue d = imm ℂ n ∧ circuitSize d = circuitSize c := by
  obtain ⟨f⟩ := countable_field_embeds_complex K
  refine ⟨c.mapCoefficients f, ?_, circuitSize_mapCoefficients f c⟩
  rw [circuitValue_mapCoefficients, hc, map_imm]

/-- 在 `ℂ` 上逐点成立的任意实值门数下界都能传递到
每一个可数零特征域。 -/
theorem countable_circuit_bound_of_complex {K : Type u} [Field K] [CharZero K]
    [Countable K] {n : ℕ} {b : ℝ}
    (h : ∀ d : Depth5Circuit ℂ n,
      circuitValue d = imm ℂ n → b ≤ (circuitSize d : ℝ))
    (c : Depth5Circuit K n) (hc : circuitValue c = imm K n) :
    b ≤ (circuitSize c : ℝ) := by
  obtain ⟨d, hd, hs⟩ := exists_complex_circuit_of_countable c hc
  simpa only [hs] using h d hd

/-- 限制到系数子域后，IMM 恒等式成立与否不变。 -/
theorem restrictCircuit_computes_imm {K : Type u} [Field K] {n : ℕ}
    (c : Depth5Circuit K n) :
    circuitValue (restrictCircuit c) = imm (circuitCoefficientField c) n ↔
      circuitValue c = imm K n := by
  have hi := MvPolynomial.map_injective (σ := Fin n × Fin n × Fin n)
    (circuitCoefficientField c).subtype
    (circuitCoefficientField c).subtype.injective
  rw [← hi.eq_iff, map_circuitValue_restrictCircuit, map_imm]

/-- 每个零特征域上的 IMM 电路都可在复数域上以相同规模实现。
只需嵌入实际出现的有限多个系数，无须嵌入整个域。 -/
theorem exists_complex_circuit {K : Type u} [Field K] [CharZero K]
    {n : ℕ} (c : Depth5Circuit K n) (hc : circuitValue c = imm K n) :
    ∃ d : Depth5Circuit ℂ n, circuitValue d = imm ℂ n ∧ circuitSize d = circuitSize c := by
  obtain ⟨d, hd, hs⟩ := exists_complex_circuit_of_countable (restrictCircuit c)
    ((restrictCircuit_computes_imm c).mpr hc)
  exact ⟨d, hd, hs.trans (circuitSize_restrictCircuit c)⟩

/-- 复数域上逐点成立的门数下界在任意零特征域上都成立。 -/
theorem circuit_bound_of_complex {K : Type u} [Field K] [CharZero K]
    {n : ℕ} {b : ℝ}
    (h : ∀ d : Depth5Circuit ℂ n,
      circuitValue d = imm ℂ n → b ≤ (circuitSize d : ℝ))
    (c : Depth5Circuit K n) (hc : circuitValue c = imm K n) :
    b ≤ (circuitSize c : ℝ) := by
  obtain ⟨d, hd, hs⟩ := exists_complex_circuit c hc
  simpa only [hs] using h d hd

/-- 推广到零特征域时所用的绝对阈值与复数域情形
相同。此次推导只需复数域上的确切结论，
无须其他下界假设。 -/
theorem characteristic_zero_depth_five_lower_bound_of_complex
    (h : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ c : Depth5Circuit ℂ n,
      circuitValue c = imm ℂ n →
      (n : ℝ) ^ (Real.sqrt (n : ℝ) / 400) ≤ (circuitSize c : ℝ)) :
    ∃ n0 : ℕ, ∀ (K : Type u) [Field K] [CharZero K], ∀ n : ℕ, n0 ≤ n →
      ∀ c : Depth5Circuit K n, circuitValue c = imm K n →
      (n : ℝ) ^ (Real.sqrt (n : ℝ) / 400) ≤ (circuitSize c : ℝ) := by
  obtain ⟨n0, h0⟩ := h
  refine ⟨n0, ?_⟩
  intro K _ _ n hn c hc
  exact circuit_bound_of_complex (h0 n hn) c hc

end Problem335

end

end OAI

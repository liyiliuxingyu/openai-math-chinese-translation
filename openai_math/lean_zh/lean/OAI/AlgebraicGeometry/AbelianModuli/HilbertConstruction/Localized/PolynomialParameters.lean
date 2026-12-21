import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.EvaluationIdeal
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Regular.SequenceFlatBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 多项式参数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.PolynomialParameters

noncomputable section

/-! 将多项式环在有理点处局部化，得到一个由极大理想的生成元组成的正则序列，长度恰为坐标维数。 -/
universe u v w
open IsLocalRing

local instance evaluationKernelPrime {K : Type u} [Field K] {ι : Type v} (a : ι → K) :
    (RingHom.ker (MvPolynomial.eval a)).IsPrime := by
  let := Polynomial.EvaluationIdeal.polynomial_evaluation_kernel_isMaximal a
  infer_instance

theorem localized_polynomial_regular_parameters
    {K : Type u} [Field K] {ι : Type v} [Finite ι] (a : ι → K)
    (S : Type w) [CommRing S] [Algebra (MvPolynomial ι K) S]
    [IsLocalRing S] [IsLocalization.AtPrime S (RingHom.ker (MvPolynomial.eval a))] :
    ∃ rs : List S, Regular.SequenceBasic.RingTheory.Sequence.IsRegular S rs ∧ Regular.SequenceBasic.Ideal.ofList rs = maximalIdeal S ∧
      rs.length = Nat.card ι := by
  let p : Ideal (MvPolynomial ι K) := RingHom.ker (MvPolynomial.eval a)
  let : p.IsMaximal := Polynomial.EvaluationIdeal.polynomial_evaluation_kernel_isMaximal a
  obtain ⟨rs, hreg, hgen, hlen⟩ := Polynomial.EvaluationIdeal.polynomial_evaluation_regular_generators a
  have hmem : ∀ r ∈ rs, r ∈ p := by
    intro r hr
    change r ∈ RingHom.ker (MvPolynomial.eval a)
    rw [← hgen]
    exact Ideal.subset_span hr
  refine ⟨rs.map (algebraMap (MvPolynomial ι K) S),
    Regular.SequenceFlatBaseChange.weaklyRegular_regular_localization S p hreg.1 hmem, ?_, ?_⟩
  · rw [← Regular.SequenceBasic.Ideal.map_ofList, hgen]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal p S
  · simpa only [List.length_map] using hlen

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.PolynomialParameters

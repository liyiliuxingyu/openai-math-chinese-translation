import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.UnramifiedParameters
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 由到基域的收缩映射确定参数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.RationalRetractionParameters

noncomputable section

/-! 到基域的收缩映射确定了给出显式正则参数所需的有理点。点所满足的条件由收缩映射推出，无须另作假设。 -/
universe u v w
open IsLocalRing

theorem polynomial_flat_unramified_retraction_regular_parameters
    {K : Type u} [Field K] {ι : Type v} [Finite ι]
    (B : Type w) [CommRing B] [IsLocalRing B]
    [Algebra (MvPolynomial ι K) B]
    [Algebra.EssFiniteType (MvPolynomial ι K) B]
    [Algebra.FormallyUnramified (MvPolynomial ι K) B]
    [Module.Flat (MvPolynomial ι K) B]
    (ε : B →+* K)
    (hsplit : (ε.comp (algebraMap (MvPolynomial ι K) B)).comp MvPolynomial.C =
      RingHom.id K) :
    ∃ rs : List B, Regular.SequenceBasic.RingTheory.Sequence.IsRegular B rs ∧ Regular.SequenceBasic.Ideal.ofList rs = maximalIdeal B ∧
      rs.length = Nat.card ι := by
  let φ := algebraMap (MvPolynomial ι K) B
  let a : ι → K := fun i => ε (φ (MvPolynomial.X i))
  have hsurj : Function.Surjective ε := by
    intro k
    exact ⟨φ (MvPolynomial.C k), RingHom.congr_fun hsplit k⟩
  have hker : RingHom.ker ε = maximalIdeal B := IsLocalRing.ker_eq_maximalIdeal ε hsurj
  have heval : ε.comp φ = MvPolynomial.eval a := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simpa only [RingHom.comp_apply, MvPolynomial.eval_C, RingHom.id_apply] using
        RingHom.congr_fun hsplit k
    · intro i
      simp [a]
  apply UnramifiedParameters.polynomial_unramified_flat_local_regular_parameters a B
  ext f
  change φ f ∈ maximalIdeal B ↔ MvPolynomial.eval a f = 0
  rw [← hker]
  change ε (φ f) = 0 ↔ MvPolynomial.eval a f = 0
  rw [← RingHom.comp_apply, heval]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.RationalRetractionParameters

module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis
public import OAI.NumberTheory.Transcendence.Proofs.EulerPi
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-! # 混合 Tate 动机和 1-动机的数值周期 -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- 代数数的复对数在有理数域上线性无关的情形。 -/
theorem algebraicIndependent_logarithms.{u} :
    ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ :=
  Exponential.LogAI.assembled

/-- π 与所有素数的对数合在一起代数无关。 -/
theorem algebraicIndependent_pi_primeLogs :
    AlgebraicIndependent ℚ̄ (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) :=
  Exponential.PiAndPrimeLogs.assembled

end OAI.NumberTheory.Transcendence.MixedTate

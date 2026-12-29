import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.Finite
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 超越元各次幂的线性无关性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TranscendentalPowerIndependence

noncomputable section

/-! 超越元的各次幂线性无关，因而任何能实现这些幂的一个初始段的有限维截面空间都有相应的维数下界。 -/

universe u v w

variable {K : Type u} [Field K] {R : Type v} [CommRing R] [Algebra K R]

theorem transcendental_powers_linearIndependent (x : R) (hx : Transcendental K x) :
    LinearIndependent K (fun n : ℕ => x ^ n) := by
  have h := (Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa only [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow, Function.comp_def,
    AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X] using h

theorem transcendental_initialPowers_linearIndependent (x : R) (hx : Transcendental K x) (d : ℕ) :
    LinearIndependent K (fun i : Fin (d + 1) => x ^ (i : ℕ)) :=
  (transcendental_powers_linearIndependent x hx).comp _ Fin.val_injective

theorem transcendental_powerValues_dimension_bound
    {V : Type w} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (φ : V →ₗ[K] R) (x : R) (hx : Transcendental K x) (d : ℕ)
    (v : Fin (d + 1) → V) (hv : ∀ i, φ (v i) = x ^ (i : ℕ)) :
    d + 1 ≤ Module.finrank K V := by
  have h : LinearIndependent K (fun i => φ (v i)) := by
    simpa only [hv] using transcendental_initialPowers_linearIndependent x hx d
  simpa only [Fintype.card_fin] using (LinearIndependent.of_comp φ h).fintype_card_le_finrank

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TranscendentalPowerIndependence

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Configuration.FrameRankInvariance
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BalancedChart.OrbitPointEquivalence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 多项式秩的不变性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BalancedChart.PolynomialRankInvariance

noncomputable section

/-! 多项式的平坦性与秩条件在平衡坐标图的实际构型轨道上
有良好定义。对任意系数环，相同的坐标图求值映射
给出相同的秩条件。 -/
open scoped Classical
universe u
variable {A : Type u} [CommRing A] {n m : ℕ}

def ConfigurationPolynomialFlatRank (w : Fin m → Fin (n + 1) → A) (D k : ℕ) : Prop :=
  Module.Flat A ((Fin m → A) ⧸ (Matrix.toLin' (Configuration.MonomialMatrix.configurationMonomialMatrix w D)).range) ∧
    ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A)
      ((Fin m → A) ⧸ (Matrix.toLin' (Configuration.MonomialMatrix.configurationMonomialMatrix w D)).range) p + k = m

theorem configurationPolynomialFlatRank_of_frameOrbit
    (v w : Fin m → Fin (n + 1) → A)
    (T : (Fin (n + 1) → A) ≃ₗ[A] (Fin (n + 1) → A)) (s : Fin m → Aˣ)
    (h : ∀ z, w z = (s z : A) • T (v z)) (D k : ℕ) :
    ConfigurationPolynomialFlatRank w D k ↔ ConfigurationPolynomialFlatRank v D k := by
  have hw : w = fun z j => (s z : A) * T (v z) j :=
    funext (fun z => funext (fun j => congrFun (h z) j))
  rw [hw]
  exact Configuration.FrameRankInvariance.configurationMonomialMatrix_flatRank_frameChange_iff v D T s k m

variable {R : Type u} [CommRing R] [Algebra R A]

theorem balancedChart_equal_evaluation_polynomialFlatRank
    (i : Fin m) (σ : Fin (n + 1) → Fin m) (e : Fin m) (c : Fin m → Fin (n + 1))
    (a : (Fin (n + 1) → Fin m) → ℕ) (C : Fin m → (Fin (n + 1) → Fin m) → ℕ)
    (ha : a ∈ Balanced.ExponentFiniteGeneration.balancedExponentMonoid DeterminantBlockDegrees.labeledDeterminantWeight)
    (hC : ∀ z, C z + Frame.CoordinateExponents.frameCoordinateExponent σ e z (c z) = a)
    (hframe : Frame.ChartDenominators.frameDiscriminantExponent σ e ≤ a)
    (v w : Fin m → Fin (n + 1) → A)
    (hv : IsUnit (Balanced.MonomialAlgebra.exponentMonomial (fun τ => LabeledDeterminantPolynomials.labeledDeterminant τ v) a))
    (hw : IsUnit (Balanced.MonomialAlgebra.exponentMonomial (fun τ => LabeledDeterminantPolynomials.labeledDeterminant τ w) a))
    (heval : Balanced.ConfigurationChartEvaluation.balancedConfigurationChartEvaluation (R := R) i v a ha hv =
      Balanced.ConfigurationChartEvaluation.balancedConfigurationChartEvaluation (R := R) i w a ha hw) (D k : ℕ) :
    ConfigurationPolynomialFlatRank w D k ↔ ConfigurationPolynomialFlatRank v D k := by
  obtain ⟨T, s, hs⟩ := FiberOrbits.balancedChart_equal_evaluation_implies_same_orbit
    i σ e c a C ha hC hframe v w hv hw heval
  exact configurationPolynomialFlatRank_of_frameOrbit v w T s hs D k

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BalancedChart.PolynomialRankInvariance

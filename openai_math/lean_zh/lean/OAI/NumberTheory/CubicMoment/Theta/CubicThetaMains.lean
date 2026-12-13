import OAI.NumberTheory.CubicMoment.Theta.CubicThetaPrimeComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 精确的一阶矩及固定角参数的两个主定理。 -/
noncomputable section
open Filter Asymptotics
namespace CubicFirstMoment

theorem patterson_angularComparison : AngularComparisonStatement :=
  cubicTheta_primeComparison

theorem patterson_angularCancellation : AngularCancellationStatement :=
  angularCancellation_of_comparison patterson_angularComparison
    (angularPrimeModel_isLittleO (fixedAngularPrimeExplicitEstimate_of_primitive primitiveAngularHeckeInput_proved))

theorem patterson_firstMoment : FirstMomentStatement := by
  have hc := patterson_angularComparison 0
  have hp := primeModel_asymptotic_of_PNT primaryPrimePNT_proved
  apply (hc.add hp).congr' ?_ Filter.EventuallyEq.rfl
  apply Filter.Eventually.of_forall
  intro X
  dsimp only
  have he : primeComparisonCoefficient 0=fun p => gaussAtPrime p-angularPrimeModel 0 p := by
    funext p
    simp only [primeComparisonCoefficient,angularPrimeModel,theta_zero,one_mul]
  change primeCutoffSum (primeComparisonCoefficient 0) X+_=_
  rw [he,primeCutoffSum_sub]
  ring

theorem patterson_mainResults :
    FirstMomentStatement ∧ AngularComparisonStatement ∧ AngularCancellationStatement :=
  ⟨patterson_firstMoment,patterson_angularComparison,patterson_angularCancellation⟩

end CubicFirstMoment

end

end OAI

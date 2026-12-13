import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.CriticalStrip
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

/-- 对每个数域，将其戴德金 ζ 函数消去极点后得到一个整函数，
它在 1 处非零，且在临界带内的全部零点都位于临界线上。 -/
theorem dedekindZeta_criticalLine :
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound

/-- 有理数域的情形推出 Mathlib 所表述的黎曼猜想。 -/
theorem riemannHypothesis : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis dedekindZeta_criticalLine

/-- 对每个有限阶 Hecke 特征，略去任意有限个欧拉因子后，
所得函数具有在临界带内解析的延拓，且延拓在临界带内的所有零点
都位于临界线上。 -/
theorem exists_heckeLFunction :
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L :=
  heckeCriticalStrip_of_criticalLine dedekindZeta_criticalLine

/-- 对每个有限维 Artin 表示，略去任意有限个欧拉因子后，所得函数存在延拓，
该延拓在临界带内的所有零点与极点都位于临界线上。 -/
theorem exists_artinLFunction :
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      RegularOffCriticalLine L :=
  artinCriticalStrip_of_criticalLine dedekindZeta_criticalLine

end OAI.NumberTheory.ExtendedRiemannHypothesis

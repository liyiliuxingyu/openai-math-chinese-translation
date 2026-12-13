import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 主 Eisenstein 元、剩余特征标、Gauss 和以及一阶矩目标命题的定义。 -/

section

noncomputable section
open scoped BigOperators
open Module
attribute [local instance] Classical.propDecidable

namespace CubicFirstMoment

def omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

def eisensteinRing : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {omega}
abbrev Eisenstein := eisensteinRing

def omegaE : Eisenstein :=
  ⟨omega, Algebra.subset_adjoin (Set.mem_singleton omega)⟩

def norm (a : Eisenstein) : ℝ := Complex.normSq (a : ℂ)

def normNat (a : Eisenstein) : ℕ := ⌊norm a⌋₊

def primary (a : Eisenstein) : Prop := (3 : Eisenstein) ∣ a - 1

def primaryPrime (a : Eisenstein) : Prop := primary a ∧ Prime a

def modulus (a : Eisenstein) : Ideal Eisenstein := Ideal.span {a}

abbrev Residues (a : Eisenstein) := Eisenstein ⧸ modulus a

def residueRepresentative (a : Eisenstein) (v : Residues a) : Eisenstein :=
  Classical.choose (Ideal.Quotient.mk_surjective v)

def cubicSymbolAtPrime (p v : Eisenstein) : ℂ :=
  if IsUnit (Ideal.Quotient.mk (modulus p) v) then
    if h : ∃ j : Fin 3,
        Ideal.Quotient.mk (modulus p) (v ^ ((normNat p - 1) / 3)) =
          Ideal.Quotient.mk (modulus p) (omegaE ^ (j : ℕ)) then
      omega ^ ((Classical.choose h : Fin 3) : ℕ)
    else 0
  else 0

def additivePhase (p v : Eisenstein) : ℂ :=
  let z : ℂ := (v : ℂ) / (p : ℂ)
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + star z))

def gaussAtPrime (p : Eisenstein) : ℂ :=
  (Real.sqrt (norm p) : ℂ)⁻¹ *
    ∑' v : Residues p,
      cubicSymbolAtPrime p (residueRepresentative p v) *
        additivePhase p (residueRepresentative p v)

def cStar : ℝ := (2 * Real.pi) ^ (2 / 3 : ℝ) / (3 * Real.Gamma (2 / 3))

def primeCutoffSum (f : Eisenstein → ℂ) (X : ℝ) : ℂ :=
  ∑' p : Eisenstein, if primaryPrime p ∧ norm p ≤ X then f p else 0

def firstMomentScale (X : ℝ) : ℝ := X ^ (5 / 6 : ℝ) / Real.log X

def FirstMomentStatement : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X : ℝ => primeCutoffSum gaussAtPrime X -
      (((6 / 5 : ℝ) * cStar * firstMomentScale X : ℝ) : ℂ))
    firstMomentScale

def theta (ℓ : ℤ) (a : Eisenstein) : ℂ := ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ ℓ

def AngularComparisonStatement : Prop :=
  ∀ ℓ : ℤ, Asymptotics.IsLittleO Filter.atTop
    (primeCutoffSum (fun p => theta ℓ p *
       (gaussAtPrime p - ((cStar * norm p ^ (-1 / 6 : ℝ) : ℝ) : ℂ))))
    firstMomentScale

def AngularCancellationStatement : Prop :=
  ∀ ℓ : ℤ, ℓ ≠ 0 → Asymptotics.IsLittleO Filter.atTop
    (primeCutoffSum (fun p => theta ℓ p * gaussAtPrime p)) firstMomentScale

/-- 对所有主 Eisenstein 素元求和的一阶矩的精确渐近式。 -/
theorem patterson_firstMoment : FirstMomentStatement := by
  sorry

/-- 在每个固定的整数角向模态下与模型作比较。 -/
theorem patterson_angularComparison : AngularComparisonStatement := by
  sorry

/-- 每个非零角向模态在一阶矩尺度上的抵消。 -/
theorem patterson_angularCancellation : AngularCancellationStatement := by
  sorry

end CubicFirstMoment
end
end

end OAI

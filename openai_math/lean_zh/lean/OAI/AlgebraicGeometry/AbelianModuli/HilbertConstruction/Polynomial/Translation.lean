import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.VariableSequence
import Mathlib.Algebra.Algebra.Equiv
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 平移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.Translation

noncomputable section

/-! 平移将多项式变量组成的正则序列变为任意有理点处的坐标差所组成的序列。 -/
universe u v
variable {R : Type u} [CommRing R] {ι : Type v}

def polynomialTranslation (a : ι → R) : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (a i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i))
    (by ext i; simp)
    (by ext i; simp)

@[simp] theorem polynomialTranslation_X (a : ι → R) (i : ι) :
    polynomialTranslation a (MvPolynomial.X i) =
      MvPolynomial.X i - MvPolynomial.C (a i) :=
  MvPolynomial.aeval_X _ _

theorem coordinate_difference_list_regular [Nontrivial R]
    (a : ι → R) (xs : List ι) (hxs : xs.Nodup) :
    Regular.SequenceBasic.RingTheory.Sequence.IsRegular (MvPolynomial ι R)
      (xs.map fun i => MvPolynomial.X i - MvPolynomial.C (a i)) := by
  have hcongr : Regular.SequenceBasic.RingTheory.Sequence.IsRegular (MvPolynomial ι R) (xs.map (MvPolynomial.X : ι → MvPolynomial ι R)) ↔
      Regular.SequenceBasic.RingTheory.Sequence.IsRegular (MvPolynomial ι R)
        (xs.map fun i => MvPolynomial.X i - MvPolynomial.C (a i)) := by
    apply Regular.SequenceBasic.AddEquiv.isRegular_congr
      (e := (polynomialTranslation a).toRingEquiv.toAddEquiv)
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro i _ p
    change polynomialTranslation a (MvPolynomial.X i * p) =
      (MvPolynomial.X i - MvPolynomial.C (a i)) * polynomialTranslation a p
    rw [map_mul, polynomialTranslation_X]
  exact hcongr.mp (VariableSequence.variable_list_regular xs hxs)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.Translation

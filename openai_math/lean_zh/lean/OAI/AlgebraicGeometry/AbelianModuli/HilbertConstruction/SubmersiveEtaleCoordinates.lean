import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubmersiveSplitJacobian
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 浸没表示的平展坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubmersiveEtaleCoordinates

noncomputable section

/-! 浸没表示在以未选取的变量为变元的多项式代数上是平展的。 -/

universe u v w t

variable (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {ι : Type w} {σ : Type t} [Finite σ] (P : Algebra.SubmersivePresentation R S ι σ)

def submersiveEtalePresentation :
    letI := SubmersiveSplitGenerators.submersiveFreeVariableAlgebra R S P.map P.val
    Algebra.SubmersivePresentation (MvPolynomial (SubmersivePolynomialSplit.UnselectedVariables P.map) R) S σ σ := by
  letI := SubmersiveSplitGenerators.submersiveFreeVariableAlgebra R S P.map P.val
  exact
    { toPreSubmersivePresentation := SubmersiveSplitJacobian.submersiveSplitPrePresentation R S P.toPreSubmersivePresentation
      jacobian_isUnit :=
        (SubmersiveSplitJacobian.submersiveSplitPrePresentation_jacobian R S P.toPreSubmersivePresentation).symm ▸
          P.jacobian_isUnit }

theorem submersiveEtalePresentation_dimension :
    letI := SubmersiveSplitGenerators.submersiveFreeVariableAlgebra R S P.map P.val
    (submersiveEtalePresentation R S P).dimension = 0 := by
  simp only [Algebra.Presentation.dimension, Nat.sub_self]

theorem submersiveEtaleCoordinates :
    letI := SubmersiveSplitGenerators.submersiveFreeVariableAlgebra R S P.map P.val
    Algebra.Etale (MvPolynomial (SubmersivePolynomialSplit.UnselectedVariables P.map) R) S := by
  let := SubmersiveSplitGenerators.submersiveFreeVariableAlgebra R S P.map P.val
  have : Algebra.IsStandardSmoothOfRelativeDimension 0
      (MvPolynomial (SubmersivePolynomialSplit.UnselectedVariables P.map) R) S :=
    (submersiveEtalePresentation R S P).isStandardSmoothOfRelativeDimension
      (submersiveEtalePresentation_dimension R S P)
  infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubmersiveEtaleCoordinates

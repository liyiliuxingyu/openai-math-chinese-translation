import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubmersiveEtaleCoordinates
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EtaleDomainReduced
import Mathlib.RingTheory.Smooth.Flat
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 整环上的标准光滑代数的约化性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StandardSmoothDomainReduced

noncomputable section

/-! 用显式的平展坐标证明整环上的标准光滑代数是约化的。 -/

universe u v w t

theorem submersivePresentation_domain_isReduced (R : Type u) (S : Type v)
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    {ι : Type w} {σ : Type t} [Finite σ] (P : Algebra.SubmersivePresentation R S ι σ) :
    IsReduced S := by
  let := SubmersiveSplitGenerators.submersiveFreeVariableAlgebra R S P.map P.val
  have := SubmersiveEtaleCoordinates.submersiveEtaleCoordinates R S P
  exact EtaleDomainReduced.flat_unramified_domain_isReduced (MvPolynomial (SubmersivePolynomialSplit.UnselectedVariables P.map) R) S

theorem standardSmooth_domain_isReduced (R : Type u) (S : Type v)
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Algebra.IsStandardSmooth R S] :
    IsReduced S := by
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := S)
  exact submersivePresentation_domain_isReduced R S P

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StandardSmoothDomainReduced

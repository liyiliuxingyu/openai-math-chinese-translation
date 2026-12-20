import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.LinearCoordinates
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.Coordinates
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ProjectivePresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 商的参数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.QuotientParameters

noncomputable section

/-!
对每个次数的齐次多项式模，构造参数化其固定秩商模的实际射影参数概形，
并在仿射测试概形上给出分类。
这里不预设 Hilbert 族的平坦性或任何可表性定理。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable (σ : Type v) [Finite σ] (d r : ℕ)

def homogeneousLiftedCoordinates (A : Type (max u v)) [CommRing A] :
    MvPolynomial.homogeneousSubmodule σ A d ≃ₗ[A]
      (ULift.{u} (Coordinates.HomogeneousMonomials σ d) → A) :=
  (Coordinates.homogeneousCoordinates A σ d).trans (LinearEquiv.funCongrLeft A A Equiv.ulift)

def homogeneousQuotientParameterScheme (S : Scheme.{max u v}) : Over S :=
  Grassmann.ParameterScheme.grassmannParameterScheme (ι := ULift.{max u v} (Fin r))
    (ν := ULift.{u} (Coordinates.HomogeneousMonomials σ d)) S

def homogeneousQuotientAffinePointEquiv {S : Scheme.{max u v}}
    (A : CommRingCat.{max u v}) (f : Spec A ⟶ S) :
    Module.Grassmannian A (MvPolynomial.homogeneousSubmodule σ A d) r ≃
      (Over.mk f ⟶ homogeneousQuotientParameterScheme σ d r S) := by
  have e := Grassmann.LinearCoordinates.grassmannCoordinateAffinePointEquiv (ι := ULift.{max u v} (Fin r))
    (ν := ULift.{u} (Coordinates.HomogeneousMonomials σ d)) A f (homogeneousLiftedCoordinates σ d A)
  simp only [Fintype.card_ulift, Fintype.card_fin] at e
  exact e

def homogeneousQuotientProjectivePresentation [Nonempty σ] (S : Scheme.{max u v}) :
    Projective.ProjectivePresentations.ProjectivePresentation (homogeneousQuotientParameterScheme σ d r S) :=
  Grassmann.ProjectivePresentation.grassmannProjectivePresentation (ι := ULift.{max u v} (Fin r))
    (ν := ULift.{u} (Coordinates.HomogeneousMonomials σ d)) S

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.QuotientParameters

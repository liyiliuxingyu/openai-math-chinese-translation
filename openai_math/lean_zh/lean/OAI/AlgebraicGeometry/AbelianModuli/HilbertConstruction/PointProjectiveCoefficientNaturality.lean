import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PointPolynomialCoefficientNaturality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.CoefficientNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 点的射影作用关于系数的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PointProjectiveCoefficientNaturality

noncomputable section

/-! 点坐标变换的实际射影作用
与沿系数环的谱所作的基变换可交换。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R A : Type u} [CommRing R] [CommRing A] {n : ℕ}

theorem pointCoordinateProjectiveIso_coefficient_natural
    (φ : R →+* A) (T : (Fin (n + 1) → R) ≃ₗ[R] (Fin (n + 1) → R)) :
    (PointCoordinateProjectiveAction.pointCoordinateProjectiveIso (PointCoordinateCoefficientChange.pointCoordinateBaseChangeEquiv φ T)).hom.left ≫
        Projective.CoefficientFunctoriality.polynomialProjectiveMap (CommRingCat.ofHom φ) n =
      Projective.CoefficientFunctoriality.polynomialProjectiveMap (CommRingCat.ofHom φ) n ≫ (PointCoordinateProjectiveAction.pointCoordinateProjectiveIso T).hom.left := by
  have H : (HilbertScheme.Presentations.Graded.BaseChange.GradedHilbert.gradedCoefficientMap (n := n) φ).comp
      (GradedLinearCoordinateIsomorphism.gradedLinearCoordinateMap (Dual.CoordinateTransform.pointCoordinateCoefficientTransform T).toLinearMap) =
        (GradedLinearCoordinateIsomorphism.gradedLinearCoordinateMap (Dual.CoordinateTransform.pointCoordinateCoefficientTransform (PointCoordinateCoefficientChange.pointCoordinateBaseChangeEquiv φ T)).toLinearMap).comp
          (HilbertScheme.Presentations.Graded.BaseChange.GradedHilbert.gradedCoefficientMap φ) := by
    apply GradedRingHom.ext
    intro p
    exact RingHom.congr_fun (PointPolynomialCoefficientNaturality.pointCoordinateSubstitution_coefficient_natural φ T) p
  change Proj.map (GradedLinearCoordinateIsomorphism.gradedLinearCoordinateMap
    (Dual.CoordinateTransform.pointCoordinateCoefficientTransform (PointCoordinateCoefficientChange.pointCoordinateBaseChangeEquiv φ T)).toLinearMap) _ ≫
      Proj.map (HilbertScheme.Presentations.Graded.BaseChange.GradedHilbert.gradedCoefficientMap φ) _ = Proj.map (HilbertScheme.Presentations.Graded.BaseChange.GradedHilbert.gradedCoefficientMap φ) _ ≫
        Proj.map (GradedLinearCoordinateIsomorphism.gradedLinearCoordinateMap (Dual.CoordinateTransform.pointCoordinateCoefficientTransform T).toLinearMap) _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  exact H.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PointProjectiveCoefficientNaturality

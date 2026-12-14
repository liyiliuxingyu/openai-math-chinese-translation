import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineProjective.Charts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 点的提升 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineProjective.PointLifts

noncomputable section

/-! 射影坐标图的仿射点可提升到其自身的系数环上的射影空间。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R A : CommRingCat.{u}} {n : ℕ}

def affineProjectivePointCoefficients (a : Spec A ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace R n).left) : R ⟶ A :=
  (Spec.fullyFaithful.preimage (a ≫ (Projective.ProjectivePresentations.affineProjectiveSpace R n).hom)).unop

theorem affineProjectivePointCoefficients_spec (a : Spec A ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace R n).left) :
    Spec.map (affineProjectivePointCoefficients a) = a ≫ (Projective.ProjectivePresentations.affineProjectiveSpace R n).hom :=
  Spec.fullyFaithful.map_preimage _

def affineProjectivePointLift (a : Spec A ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace R n).left) :
    Spec A ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace A n).left :=
  (Projective.CoefficientFunctoriality.polynomialProjectiveMap_isPullback (affineProjectivePointCoefficients a) n).lift a (𝟙 _) (by
    rw [Category.id_comp, affineProjectivePointCoefficients_spec])

theorem affineProjectivePointLift_map (a : Spec A ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace R n).left) :
    affineProjectivePointLift a ≫ Projective.CoefficientFunctoriality.polynomialProjectiveMap (affineProjectivePointCoefficients a) n = a :=
  (Projective.CoefficientFunctoriality.polynomialProjectiveMap_isPullback (affineProjectivePointCoefficients a) n).lift_fst _ _ _

theorem affineProjectivePointLift_over (a : Spec A ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace R n).left) :
    affineProjectivePointLift a ≫ (Projective.ProjectivePresentations.affineProjectiveSpace A n).hom = 𝟙 _ :=
  (Projective.CoefficientFunctoriality.polynomialProjectiveMap_isPullback (affineProjectivePointCoefficients a) n).lift_snd _ _ _

theorem affineProjectivePointLift_chart {S : Scheme.{u}}
    (a : Spec A ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace R n).left) (x : Spec R ⟶ S) :
    affineProjectivePointLift a ≫
      Charts.affineProjectiveChartMap (Spec.map (affineProjectivePointCoefficients a) ≫ x) n =
        a ≫ Charts.affineProjectiveChartMap x n := by
  rw [← Charts.affineProjectiveChartMap_naturality, ← Category.assoc, affineProjectivePointLift_map]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineProjective.PointLifts

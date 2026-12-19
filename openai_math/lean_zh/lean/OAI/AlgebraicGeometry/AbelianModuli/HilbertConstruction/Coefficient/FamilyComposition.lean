import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.CoordinateBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 族的复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 射影闭子概形族的实际系数拉回严格满足复合律，即界定这些族的理想层相等。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

def Closed.Families.FlatClosedFamily.coefficientPullback {R A : Type u} [CommRing R] [CommRing A] {n : ℕ}
    (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.affineProjectiveSpace R n)) (φ : CommRingCat.of R ⟶ CommRingCat.of A) :
    Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.affineProjectiveSpace A n) :=
  F.pullbackAlong (Projective.CoefficientFunctoriality.polynomialProjectiveMap φ n) (Spec.map φ)
    (Projective.CoefficientFunctoriality.polynomialProjectiveMap_isPullback φ n)

theorem Closed.Families.FlatClosedFamily.coefficientPullback_comp {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] {n : ℕ}
    (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.affineProjectiveSpace R n))
    (φ : CommRingCat.of R ⟶ CommRingCat.of A) (ψ : CommRingCat.of A ⟶ CommRingCat.of B) :
    (F.coefficientPullback φ).coefficientPullback ψ = F.coefficientPullback (φ ≫ ψ) := by
  apply Closed.Families.FlatClosedFamily.ext
  change (F.ideal.comap (Projective.CoefficientFunctoriality.polynomialProjectiveMap φ n)).comap (Projective.CoefficientFunctoriality.polynomialProjectiveMap ψ n) =
    F.ideal.comap (Projective.CoefficientFunctoriality.polynomialProjectiveMap (φ ≫ ψ) n)
  exact (F.ideal.comap_comp _ _).symm.trans
    (congrArg (fun f => F.ideal.comap f) (Projective.CoefficientFunctoriality.polynomialProjectiveMap_comp φ ψ n).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

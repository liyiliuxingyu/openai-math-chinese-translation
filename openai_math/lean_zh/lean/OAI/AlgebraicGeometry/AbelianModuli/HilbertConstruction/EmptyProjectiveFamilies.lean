import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.ParameterEquivalence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 空基上的射影族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 对于每个多项式，空基上恰有一个实际的嵌入射影希尔伯特族。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem EmptyProjectiveFamilies.idealSheaf_eq_bot_of_isEmpty {X : Scheme.{u}} [IsEmpty X] (I : X.IdealSheafData) : I = ⊥ :=
  I.ker_subschemeι.symm.trans (Scheme.Hom.ker_eq_bot_of_isIso I.subschemeι)

variable {T : Scheme.{u}} [IsEmpty T]

def Closed.Families.FlatClosedFamily.overEmpty (P : Over T) : Closed.Families.FlatClosedFamily P where
  ideal := ⊥
  flat := by
    have : IsIso ((⊥ : P.left.IdealSheafData).subschemeι ≫ P.hom) := inferInstance
    infer_instance
  locallyFinitePresentation := by
    have : IsIso ((⊥ : P.left.IdealSheafData).subschemeι ≫ P.hom) := inferInstance
    infer_instance

instance EmptyProjectiveFamilies.flatClosedFamily_subsingleton_of_isEmpty (P : Over T) : Subsingleton (Closed.Families.FlatClosedFamily P) where
  allEq F G := by
    have : IsEmpty P.left := P.hom.base.hom.1.isEmpty
    exact Closed.Families.FlatClosedFamily.ext ((EmptyProjectiveFamilies.idealSheaf_eq_bot_of_isEmpty F.ideal).trans
      (EmptyProjectiveFamilies.idealSheaf_eq_bot_of_isEmpty G.ideal).symm)

def EmptyProjectiveFamilies.emptyRelativeProjectiveHilbertFamily (n : ℕ) (P : Polynomial ℚ) :
    RelativeProjective.Families.RelativeProjectiveHilbertFamily T n P where
  family := Closed.Families.FlatClosedFamily.overEmpty (Projective.ProjectivePresentations.projectiveSpaceOver T n)
  fieldHilbert K _ x := isEmptyElim (x (⊥ : PrimeSpectrum K))

instance EmptyProjectiveFamilies.relativeProjectiveHilbertFamily_subsingleton_of_isEmpty (n : ℕ) (P : Polynomial ℚ) :
    Subsingleton (RelativeProjective.Families.RelativeProjectiveHilbertFamily T n P) where
  allEq F G := RelativeProjective.Families.RelativeProjectiveHilbertFamily.ext (Subsingleton.elim F.family G.family)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

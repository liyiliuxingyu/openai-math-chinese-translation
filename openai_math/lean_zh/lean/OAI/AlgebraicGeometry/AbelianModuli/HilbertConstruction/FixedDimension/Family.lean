import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FixedDimension.Representation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FixedDimension.Family

noncomputable section

/-! 固定维数的 Hilbert 泛族具有显式的射影表示，并具备构造有界运算参数所需的各项几何结构实例。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

instance fixedDimensionHilbertParameter_noetherian (S : Scheme.{u}) [IsNoetherian S]
    (n : ℕ) (P : Polynomial ℚ) (g : ℕ) : IsNoetherian (Parameters.fixedDimensionHilbertParameter S n P g).left :=
  (Parameters.fixedDimensionHilbertParameterQuasiProjectivePresentation S n P g).noetherian

instance fixedDimensionHilbertUniversalFamily_proper (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) (g : ℕ) :
    IsProper (Parameters.fixedDimensionHilbertUniversalFamily S n P g).family.scheme.hom :=
  (Parameters.fixedDimensionHilbertUniversalFamily S n P g).family.proper

instance fixedDimensionHilbertUniversalFamily_smooth (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) (g : ℕ) :
    Smooth (Parameters.fixedDimensionHilbertUniversalFamily S n P g).family.scheme.hom := by
  have : SmoothOfRelativeDimension g (Parameters.fixedDimensionHilbertUniversalFamily S n P g).family.scheme.hom :=
    Parameters.fixedDimensionHilbertUniversalFamily_dimension S n P g
  exact SmoothOfRelativeDimension.smooth g _

def fixedDimensionHilbertUniversalProjectivePresentation (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) (g : ℕ) :
    Projective.ProjectivePresentations.ProjectivePresentation (Parameters.fixedDimensionHilbertUniversalFamily S n P g).family.scheme where
  dimension := n
  embedding := (Parameters.fixedDimensionHilbertUniversalFamily S n P g).family.inclusion
  closedImmersion := inferInstance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FixedDimension.Family

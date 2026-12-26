import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.PointedMapsAreHomomorphisms
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.RepresentingIsoPoints
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.FamilyTransport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 对偶的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在局部诺特基底上，具有射影表示的对偶阿贝尔概形之间的典范比较保持群律。该比较还可沿原阿贝尔概形之间的任意群同构传递。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

universe u

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {g : ℕ} {A B : Abelian.Schemes.AbelianScheme g S}

theorem Dual.Data.DualAbelianData.uniqueUnderlyingIso_isMonHom (D E : Dual.Data.DualAbelianData A)
    (PD : Projective.ProjectivePresentations.ProjectivePresentation D.abelian.scheme) (PE : Projective.ProjectivePresentations.ProjectivePresentation E.abelian.scheme) :
    IsMonHom (D.uniqueUnderlyingIso E).hom :=
  Projective.PointedMapsAreHomomorphisms.projectivePointedMap_isMonHom D.abelian E.abelian PD PE _ (D.uniqueUnderlyingIso_preserves_unit E)

def Dual.Data.DualAbelianData.familyComparisonIso (D : Dual.Data.DualAbelianData A) (E : Dual.Data.DualAbelianData B)
    (e : A.scheme ≅ B.scheme) [IsMonHom e.hom] : D.abelian.scheme ≅ E.abelian.scheme :=
  (D.familyTransport e).uniqueUnderlyingIso E

omit [IsLocallyNoetherian S] in
theorem Dual.Data.DualAbelianData.familyComparisonIso_preserves_unit (D : Dual.Data.DualAbelianData A) (E : Dual.Data.DualAbelianData B)
    (e : A.scheme ≅ B.scheme) [IsMonHom e.hom] :
    η[D.abelian.scheme] ≫ (D.familyComparisonIso E e).hom = η[E.abelian.scheme] :=
  (D.familyTransport e).uniqueUnderlyingIso_preserves_unit E

theorem Dual.Data.DualAbelianData.familyComparisonIso_isMonHom (D : Dual.Data.DualAbelianData A) (E : Dual.Data.DualAbelianData B)
    (e : A.scheme ≅ B.scheme) [IsMonHom e.hom]
    (PD : Projective.ProjectivePresentations.ProjectivePresentation D.abelian.scheme) (PE : Projective.ProjectivePresentations.ProjectivePresentation E.abelian.scheme) :
    IsMonHom (D.familyComparisonIso E e).hom :=
  (D.familyTransport e).uniqueUnderlyingIso_isMonHom E PD PE

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

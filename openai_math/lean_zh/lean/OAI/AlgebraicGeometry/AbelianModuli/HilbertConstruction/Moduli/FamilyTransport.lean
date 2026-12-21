import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarization.FamilyTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.Transport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.SchemeTransport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族的转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 沿族同构转移带极化和满水平结构的数据的每个分量。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj

universe u

variable {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}

/-- 将对偶、极化及有序水平结构转移到同构的阿贝尔概形上。 -/
def PolarizationData.PolarizedAbelianWithFullLevel.familyTransport (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) {B : Abelian.Schemes.AbelianScheme g S}
    (e : A.abelian.scheme ≅ B.scheme) [IsMonHom e.hom] :
    PolarizationData.PolarizedAbelianWithFullLevel g δ N S where
  abelian := B
  dual := A.dual.familyTransport e
  polarization := A.polarization.familyTransport e
  level := A.level.transport e

/-- 转移得到的完整模对象与原对象同构。 -/
def PolarizationData.PolarizedAbelianWithFullLevel.familyTransportIso (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) {B : Abelian.Schemes.AbelianScheme g S}
    (e : A.abelian.scheme ≅ B.scheme) [IsMonHom e.hom] :
    Moduli.Isomorphisms.LevelPreservingIso A (A.familyTransport e) where
  abelian := e
  dual := Iso.refl A.dual.abelian.scheme
  abelianGroup := inferInstanceAs (IsMonHom e.hom)
  dualGroup := inferInstanceAs (IsMonHom (𝟙 A.dual.abelian.scheme))
  polarization := by
    change A.polarization.isogeny.hom ≫ 𝟙 _ = e.hom ≫ (e.inv ≫ A.polarization.isogeny.hom)
    simp only [Category.comp_id, e.hom_inv_id_assoc]
  poincare := by
    let p := (Over.forget S).mapIso (Iso.refl A.dual.abelian.scheme ⊗ᵢ e)
    exact (Line.Bundles.LineBundle.pullbackIso p).right_inv (Line.Bundles.LineBundle.classOf A.dual.poincare)
  level _ _ := rfl

/-- 从概形同构出发，将阿贝尔群结构也一并转移。 -/
def PolarizationData.PolarizedAbelianWithFullLevel.transportAlong (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) {Z : Over S}
    (e : A.abelian.scheme ≅ Z) : PolarizationData.PolarizedAbelianWithFullLevel g δ N S :=
  A.familyTransport (A.abelian.transportIso e)

/-- 转移到底层同构的概形上的所有结构都给出同一个模类。 -/
def PolarizationData.PolarizedAbelianWithFullLevel.transportAlongIso (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) {Z : Over S}
    (e : A.abelian.scheme ≅ Z) : Moduli.Isomorphisms.LevelPreservingIso A (A.transportAlong e) :=
  A.familyTransportIso (A.abelian.transportIso e)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

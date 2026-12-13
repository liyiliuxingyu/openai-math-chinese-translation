import OAI.Algebra.Finitistic.Bar.CoproductHomotopy
import OAI.Algebra.Finitistic.Bar.CoproductHomBijections
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasColimitsOfShape (Discrete ℕ) C] [HasDerivedCategory.{w} C]
  (F : Discrete ℕ ⥤ CochainComplex C ℤ) (s : Cocone F) (hs : IsColimit s)
  [s.pt.IsKProjective] [∀ r, (F.obj r).IsKProjective]

/-- 若一族 K-投射上链复形的余积对象也是 K-投射的，
则该余积在导出范畴中仍为余积。 -/
def kProjectiveCoproductIsColimit : IsColimit (DerivedCategory.Q.mapCocone s) := by
  let H := HomotopyCategory.quotient C (.up ℤ)
  let hsH := homotopyCoproductIsColimit F s hs
  let hsD := mapCoproductOfHomBijections DerivedCategory.Qh (F ⋙ H) (H.mapCocone s) hsH
    (fun T => CochainComplex.IsKProjective.Qh_map_bijective s.pt T)
    (fun r T => CochainComplex.IsKProjective.Qh_map_bijective (F.obj r) T)
  letI : PreservesColimit F (H ⋙ DerivedCategory.Qh) :=
    preservesColimit_of_preserves_colimit_cocone hs hsD
  letI : PreservesColimit F (DerivedCategory.Q : CochainComplex C ℤ ⥤ _) :=
    preservesColimit_of_natIso F (DerivedCategory.quotientCompQhIso C)
  exact isColimitOfPreserves DerivedCategory.Q hs
end DerivedBar

end

end OAI

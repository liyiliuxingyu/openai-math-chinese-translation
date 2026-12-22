import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.Specialization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian.SpecializationConstancy
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 局部常值性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 平坦射影族的实际纤维 Hilbert 多项式在诺特基底上局部为常量，且只取有限多个值。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

variable {S : Scheme.{u}} [IsNoetherian S] {n : ℕ}
variable (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.projectiveSpaceOver S n))

theorem Closed.Families.FlatClosedFamily.fiberHilbertPolynomial_isLocallyConstant : IsLocallyConstant F.fiberHilbertPolynomial :=
  Noetherian.SpecializationConstancy.noetherian_isLocallyConstant_of_specialization F.fiberHilbertPolynomial
    (fun _ _ h => F.fiberHilbertPolynomial_eq_of_specializes h)

theorem Closed.Families.FlatClosedFamily.fiberHilbertPolynomial_finite_range : (Set.range F.fiberHilbertPolynomial).Finite :=
  F.fiberHilbertPolynomial_isLocallyConstant.range_finite

def Closed.Families.FlatClosedFamily.hilbertPolynomialBaseOpen (P : Polynomial ℚ) : S.Opens :=
  ⟨{s | F.fiberHilbertPolynomial s = P}, F.fiberHilbertPolynomial_isLocallyConstant.isOpen_fiber P⟩

theorem Closed.Families.FlatClosedFamily.hilbertPolynomialBaseOpen_isClosed (P : Polynomial ℚ) :
    IsClosed (F.hilbertPolynomialBaseOpen P : Set S) :=
  F.fiberHilbertPolynomial_isLocallyConstant.isClosed_fiber P

theorem Closed.Families.FlatClosedFamily.hilbertPolynomialBaseOpen_covers :
    iSup (F.hilbertPolynomialBaseOpen) = ⊤ := by
  apply top_unique
  intro s _
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨F.fiberHilbertPolynomial s, rfl⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

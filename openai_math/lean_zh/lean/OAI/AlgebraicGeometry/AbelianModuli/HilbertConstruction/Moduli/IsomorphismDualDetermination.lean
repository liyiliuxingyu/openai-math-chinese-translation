import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Poincare.DualMapFaithfulness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Isomorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同构的对偶分量的确定 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli

noncomputable section

/-! 在任意基底上，Poincaré 相容性确定每个完整模同构的对偶分量。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

theorem Isomorphisms.LevelPreservingIso.dual_hom_eq_of_poincare
    {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
    {A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S} (e : Isomorphisms.LevelPreservingIso A B)
    (d : A.dual.abelian.scheme ⟶ B.dual.abelian.scheme)
    (h : Line.Bundles.LineBundle.pullbackClass (d ⊗ₘ e.abelian.hom).left
      (Line.Bundles.LineBundle.classOf B.dual.poincare) = Line.Bundles.LineBundle.classOf A.dual.poincare) : e.dual.hom = d :=
  B.dual.dualMap_eq_of_poincare_and_familyIso e.abelian e.dual.hom d (e.poincare.trans h.symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MorphismGraphBundleSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.IntrinsicPolynomial
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 态射图像上的截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 各极化同构的实际图像有共同的内蕴张量幂截面空间，可由源上的典范图像丛算出。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {g N : ℕ} {δ : Fin g → ℕ}
variable {A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K))}

def Moduli.Isomorphisms.LevelPreservingIso.morphismGraphPowerSectionsIso (e : Moduli.Isomorphisms.LevelPreservingIso A B) (d : ℕ) :
    (Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor (MorphismGraphFamilies.morphismGraphFamily e.abelian.hom).scheme.hom).obj
      ((MorphismGraphBundleSections.morphismGraphExternalBundle e.abelian.hom A.graphBundle B.graphBundle).tensorPower d).sheaf ≃ₗ[K]
        (Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor A.abelian.scheme.hom).obj
          ((A.graphBundle.tensor A.graphBundle).tensorPower d).sheaf :=
  MorphismGraphBundleSections.morphismGraphPowerSectionsIsoOfPreserves e.abelian.hom A.graphBundle B.graphBundle e.graphBundleIso d

theorem Moduli.Isomorphisms.LevelPreservingIso.morphismGraph_sectionHilbertPolynomial_iff
    (e : Moduli.Isomorphisms.LevelPreservingIso A B) (P : Polynomial ℚ) :
    (MorphismGraphBundleSections.morphismGraphExternalBundle e.abelian.hom A.graphBundle B.graphBundle).HasSectionHilbertPolynomial
      (MorphismGraphFamilies.morphismGraphFamily e.abelian.hom).scheme.hom P ↔
        (A.graphBundle.tensor A.graphBundle).HasSectionHilbertPolynomial A.abelian.scheme.hom P :=
  Line.Bundles.LineBundle.hasSectionHilbertPolynomial_iff_of_sectionIso _ _ _ _ P e.morphismGraphPowerSectionsIso

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

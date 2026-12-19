import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.PushforwardCohomologyFiniteness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SectionAdjunction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Quasicoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 沿同构拉回上同调 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CohomologyPullbackIso

noncomputable section

/-! 沿概形同构拉回，保持线丛以其结构系数计算的实际上同调。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

def lineBundleCohomologyPullbackIso
    {X Y : Scheme.{u}} [Y.IsSeparated] {R : Type u} [CommRing R]
    (f : X ⟶ Y) [IsIso f] (p : Y ⟶ Spec (.of R)) (L : Line.Bundles.LineBundle Y) (q : ℕ) :
    (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor (Coefficient.ModulePresheaf.schemeCoefficientMap (f ≫ p)) q).obj
        (L.pullback f).sheaf ≅
      (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor (Coefficient.ModulePresheaf.schemeCoefficientMap p) q).obj L.sheaf := by
  have : (L.pullback f).sheaf.IsQuasicoherent := (L.pullback f).isQuasicoherent
  have : (Scheme.Modules.pullback f).IsEquivalence := Affine.SectionAdjunction.AffineSectionAdjunction.pullback_equivalence (asIso f)
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf
  have : IsIso η := inferInstance
  exact Affine.PushforwardCohomologyFiniteness.affinePushforwardCohomologyIso f p (L.pullback f).sheaf q ≪≫
    (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor (Coefficient.ModulePresheaf.schemeCoefficientMap p) q).mapIso (asIso η).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CohomologyPullbackIso

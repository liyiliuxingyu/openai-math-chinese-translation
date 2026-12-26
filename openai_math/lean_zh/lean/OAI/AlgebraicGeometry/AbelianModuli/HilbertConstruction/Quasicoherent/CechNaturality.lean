import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.CechComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.CohomologyNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # Čech 比较的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.CechNaturality.IntrinsicCech

noncomputable section

/-! 仿射覆盖在正次数上的比较对拟凝聚模层的实际态射具有自然性。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace _root_.AlgebraicGeometry
universe u

theorem quasicoherent_affineCover_cechCohomologyIso_naturality
    {X : Scheme.{u}} [X.IsSeparated] {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    {ι : Type u} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (haffine : ∀ i, IsAffineOpen (U i)) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((SheafOfModules.toSheaf X.ringCatSheaf).map f).hom)
        (n + 1) ≫ (CechComparison.IntrinsicCech.quasicoherent_affineCover_cechCohomologyIso N U hU haffine n).hom =
      (CechComparison.IntrinsicCech.quasicoherent_affineCover_cechCohomologyIso M U hU haffine n).hom ≫
        (Zariski.Cohomology.ZariskiCohomology.zariskiFunctor X (n + 1)).map f :=
  Cech.CohomologyNaturality.IntrinsicCech.cechHomologySuccIsoOfAcyclicIntersections_naturality U
    ((SheafOfModules.toSheaf X.ringCatSheaf).map f) hU
    (Affine.CoverCechAcyclicity.IntrinsicCech.quasicoherent_affine_intersections_acyclic M U haffine)
    (Affine.CoverCechAcyclicity.IntrinsicCech.quasicoherent_affine_intersections_acyclic N U haffine) n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.CechNaturality.IntrinsicCech

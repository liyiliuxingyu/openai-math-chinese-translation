import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntrinsicCech.SheafCohomologyComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CoverCechAcyclicity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # Čech 比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.CechComparison.IntrinsicCech

noncomputable section

/-! 对分离概形的任意仿射开覆盖，都可用原有的 Čech 复形计算拟凝聚模的正次的真正的 Zariski 上同调。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace _root_.AlgebraicGeometry
universe u

def quasicoherent_affineCover_cechCohomologyIso
    {X : Scheme.{u}} [X.IsSeparated] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (haffine : ∀ i, IsAffineOpen (U i)) (n : ℕ) :
    ((cechComplexFunctor U).obj M.presheaf).homology (n + 1) ≅
      (Zariski.Cohomology.ZariskiCohomology.zariskiFunctor X (n + 1)).obj M :=
  IntrinsicCech.SheafCohomologyComparison.cechHomologySuccIsoOfAcyclicIntersections U
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) hU
    (Affine.CoverCechAcyclicity.IntrinsicCech.quasicoherent_affine_intersections_acyclic M U haffine) n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.CechComparison.IntrinsicCech

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.SectionCoordinates
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ZeroSections
import Mathlib.LinearAlgebra.Dimension.Finrank
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛的截面空间维数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Generated.LineBundleSectionDimension

noncomputable section

/-! 若线丛有一个在某点不为零的截面，且其整体截面空间有限维，则该空间的维数为正。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem lineBundle_sections_finrank_pos_of_nonvanishing
    {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (L : Line.Bundles.LineBundle X) (s : Line.Bundles.structureModule X ⟶ L.sheaf) (x : X)
    (hx : x ∈ Ample.LineBundles.sectionNonvanishing s)
    [Module.Finite K ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor p).obj L.sheaf)] :
    0 < Module.finrank K ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor p).obj L.sheaf) := by
  let z : (Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor p).obj L.sheaf := Global.Sections.moduleSectionHomEquiv L.sheaf s
  have hz0 : Global.Sections.moduleSectionHomEquiv L.sheaf (0 : Line.Bundles.structureModule X ⟶ L.sheaf) = 0 := rfl
  have hz : z ≠ 0 := by
    intro h
    have hs : s = 0 := (Global.Sections.moduleSectionHomEquiv L.sheaf).injective (h.trans hz0.symm)
    rw [hs, L.sectionNonvanishing_zero] at hx
    exact hx
  have : Nontrivial ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor p).obj L.sheaf) := nontrivial_of_ne z 0 hz
  exact Module.finrank_pos

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Generated.LineBundleSectionDimension

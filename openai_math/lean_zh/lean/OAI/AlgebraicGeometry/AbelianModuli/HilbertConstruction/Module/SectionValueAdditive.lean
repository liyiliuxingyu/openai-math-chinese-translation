import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.Sections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面取值的可加性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.SectionValueAdditive

noncomputable section

/-! 模层截面的整体取值保持有限和。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

def moduleSectionValueAddHom {X : Scheme.{u}} (M : X.Modules) :
    (Line.Bundles.structureModule X ⟶ M) →+ Γ(M, ⊤) where
  toFun := Global.Sections.moduleSectionHomEquiv M
  map_zero' := rfl
  map_add' _ _ := rfl

theorem moduleSectionHomEquiv_sum {X : Scheme.{u}} (M : X.Modules)
    {ι : Type v} (I : Finset ι) (s : ι → (Line.Bundles.structureModule X ⟶ M)) :
    Global.Sections.moduleSectionHomEquiv M (∑ i ∈ I, s i) = ∑ i ∈ I, Global.Sections.moduleSectionHomEquiv M (s i) :=
  map_sum (moduleSectionValueAddHom M) s I

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.SectionValueAdditive

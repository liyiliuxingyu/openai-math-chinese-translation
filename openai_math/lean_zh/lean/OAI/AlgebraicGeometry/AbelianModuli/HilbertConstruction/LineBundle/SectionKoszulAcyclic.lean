import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.SectionKoszulComplex
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.ComplexLocalExactness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面的 Koszul 复形的无环性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.SectionKoszulAcyclic

noncomputable section

/-! 若一族有限多个实际线丛截面在局部包含一个标架，则其 Koszul 复形正合。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u v

theorem lineBundleSectionKoszulComplex_acyclic {X : Scheme.{u}} {ι : Type v}
    (L : Line.Bundles.LineBundle X) (M : X.Modules) (ss : List (Line.Bundles.structureModule X ⟶ L.sheaf))
    (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i)
    (hs : ∀ i, ∃ s ∈ ss, IsIso ((Scheme.Modules.pullback (U i).ι).map s)) :
    (SectionKoszulComplex.lineBundleSectionKoszulComplex L M ss).Acyclic :=
  Module.ComplexLocalExactness.moduleComplex_acyclic_of_pullback_contractible_cover _ U hU
    (fun i => SectionKoszulComplex.lineBundleSectionKoszulComplex_pullback_contractible L M ss (U i).ι (hs i))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.SectionKoszulAcyclic

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ParameterPullbackIsoComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基底映射诱导的态射相等性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.BaseMapMorphismEquality

noncomputable section

/-! 用参数拉回比较同构作共轭是单射，并且在拉回的态射上与几何基变换一致。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem overBaseMapPullbackMorphism_injective
    {S : Scheme.{u}} {T M A B : Over S} (c : T ⟶ M) :
    Function.Injective (@BaseMapPullback.overBaseMapPullbackMorphism S T M A B c) := by
  intro f g h
  simpa only [BaseMapPullback.overBaseMapPullbackMorphism, cancel_epi, cancel_mono] using h

theorem overBaseMapPullbackMorphism_pullback
    {S : Scheme.{u}} {T M A B : Over S} (c : T ⟶ M)
    (f : (Over.pullback M.hom).obj A ⟶ (Over.pullback M.hom).obj B) :
    BaseMapPullback.overBaseMapPullbackMorphism c ((Over.pullback c.left).map f) = Geometric.MorphismBaseChange.geometricFamilyMorphismBaseChange c f := by
  unfold BaseMapPullback.overBaseMapPullbackMorphism Geometric.MorphismBaseChange.geometricFamilyMorphismBaseChange
  rw [ParameterPullbackIsoComparison.overBaseMapPullbackIso_eq_singleParameter, ParameterPullbackIsoComparison.overBaseMapPullbackIso_eq_singleParameter]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.BaseMapMorphismEquality

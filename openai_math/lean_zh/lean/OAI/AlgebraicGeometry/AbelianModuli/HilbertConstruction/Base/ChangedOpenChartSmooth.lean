import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.PresentationBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 基变换后开坐标图的光滑性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Base.ChangedOpenChartSmooth

noncomputable section

/-! 当复原的环境概形光滑时，环境概形的开坐标图也变得光滑。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem baseChangedOpenChart_smooth
    {S T : Scheme.{u}} {X Y : Over S} (j : X ⟶ Y) [IsOpenImmersion j.left]
    (c : T ⟶ S) [Smooth ((Over.pullback c).obj Y).hom] :
    Smooth ((Over.pullback c).obj X).hom := by
  let j' := (Over.pullback c).map j
  have : IsOpenImmersion j'.left := MorphismProperty.of_isPullback (Projective.PresentationBaseChange.overPullback_map_isPullback j c) inferInstance
  have hs : Smooth (j'.left ≫ ((Over.pullback c).obj Y).hom) := inferInstance
  exact (congrArg Smooth j'.w).mp hs

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Base.ChangedOpenChartSmooth

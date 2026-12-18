import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.DiagramGluing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.PullbackFromCharts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 图表的整体恢复 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.DiagramGlobalRecovery

noncomputable section

/-! 在公共基上可将各坐标图上的笛卡儿恢复粘合到整个概形上。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u v

variable {J : Type v} [Category J] [Quiver.IsThin J] [Small.{u} J]
variable (F G : J ⥤ Scheme.{u})
variable [∀ {i j} (h : i ⟶ j), IsOpenImmersion (F.map h)]
variable [∀ {i j} (h : i ⟶ j), IsOpenImmersion (G.map h)]
variable [(F ⋙ Scheme.forget).IsLocallyDirected] [(G ⋙ Scheme.forget).IsLocallyDirected]

theorem cartesianDiagramGluedMap_base_isPullback (q : F ⟶ G) (hq : q.Equifibered)
    {S T : Scheme.{u}} (p : colimit F ⟶ S) (f : colimit G ⟶ T) (b : S ⟶ T)
    (hbase : ∀ i, IsPullback (q.app i) (colimit.ι F i ≫ p) (colimit.ι G i ≫ f) b) :
    IsPullback (DiagramGluing.cartesianDiagramGluedMap F G q hq) p f b :=
  Global.PullbackFromCharts.scheme_isPullback_of_cartesian_charts _ p f b (ColimitDirectedCover.colimitDiagramCover G) F.obj q.app
    (colimit.ι F) (DiagramGluing.cartesianDiagramGluedMap_isPullback F G q hq) hbase

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.DiagramGlobalRecovery

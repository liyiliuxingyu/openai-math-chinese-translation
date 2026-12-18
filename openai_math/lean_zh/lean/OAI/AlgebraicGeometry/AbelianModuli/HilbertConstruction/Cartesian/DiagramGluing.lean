import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ColimitDirectedCover
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 图表的粘合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.DiagramGluing

noncomputable section

/-! 局部有向的坐标图图表之间的笛卡儿映射可粘合，且能在每张坐标图上作笛卡儿恢复。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u v

variable {J : Type v} [Category J] [Quiver.IsThin J] [Small.{u} J]
variable (F G : J ⥤ Scheme.{u})
variable [∀ {i j} (h : i ⟶ j), IsOpenImmersion (F.map h)]
variable [∀ {i j} (h : i ⟶ j), IsOpenImmersion (G.map h)]
variable [(F ⋙ Scheme.forget).IsLocallyDirected] [(G ⋙ Scheme.forget).IsLocallyDirected]
variable (q : F ⟶ G) (hq : q.Equifibered)

def cartesianDiagramRelativeGluing : (ColimitDirectedCover.colimitDiagramCover G).RelativeGluingData where
  functor := F
  natTrans := q
  equifibered := hq

def cartesianDiagramGluedMap : colimit F ⟶ colimit G :=
  (cartesianDiagramRelativeGluing F G q hq).toBase

theorem cartesianDiagramGluedMap_ι (i : J) :
    colimit.ι F i ≫ cartesianDiagramGluedMap F G q hq = q.app i ≫ colimit.ι G i :=
  (cartesianDiagramRelativeGluing F G q hq).ι_toBase i

theorem cartesianDiagramGluedMap_isPullback (i : J) :
    IsPullback (q.app i) (colimit.ι F i) (colimit.ι G i) (cartesianDiagramGluedMap F G q hq) :=
  (cartesianDiagramRelativeGluing F G q hq).isPullback_natTrans_ι_toBase i

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.DiagramGluing

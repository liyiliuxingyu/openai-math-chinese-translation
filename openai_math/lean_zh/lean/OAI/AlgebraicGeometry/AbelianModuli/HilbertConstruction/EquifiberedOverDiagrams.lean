import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.DiagramGluing
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 切片范畴中图表的笛卡尔变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EquifiberedOverDiagrams

noncomputable section

/-! 基上的笛卡尔变换保持坐标图之间的开浸入和局部有向粘合。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {S : Scheme.{u}} {J : Type v} [Category J]
variable {F G : J ⥤ Over S} (q : F ⟶ G) (hq : q.Equifibered)

include hq

theorem equifiberedOverDiagram_forget :
    (Functor.whiskerRight q (Over.forget S)).Equifibered := hq.whiskerRight (Over.forget S)

theorem equifiberedOverDiagram_open
    [∀ {i j} (h : i ⟶ j), IsOpenImmersion (G.map h).left] {i j : J} (h : i ⟶ j) :
    IsOpenImmersion (F.map h).left :=
  MorphismProperty.of_isPullback ((equifiberedOverDiagram_forget q hq) h).flip
    (inferInstanceAs (IsOpenImmersion (G.map h).left))

theorem equifiberedOverDiagram_locallyDirected [Quiver.IsThin J]
    [∀ {i j} (h : i ⟶ j), IsOpenImmersion (G.map h).left]
    [((G ⋙ Over.forget S) ⋙ Scheme.forget).IsLocallyDirected] :
    ((F ⋙ Over.forget S) ⋙ Scheme.forget).IsLocallyDirected := by
  have {i j : J} (h : i ⟶ j) : IsOpenImmersion ((F ⋙ Over.forget S).map h) :=
    equifiberedOverDiagram_open q hq h
  exact Scheme.isLocallyDirected_of_equifibered_of_injective
    (Functor.whiskerRight q (Over.forget S)) (equifiberedOverDiagram_forget q hq)
    (fun {_ _} h => ((F ⋙ Over.forget S).map h).isOpenEmbedding.injective)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EquifiberedOverDiagrams

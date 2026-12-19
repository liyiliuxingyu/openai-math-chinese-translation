import Mathlib.CategoryTheory.Comma.Over.Pullback
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 图表的基变换与复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DiagramBaseChangeComposition

noncomputable section

/-! 对图表作迭代基变换自然地等同于沿复合态射作基变换。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v w u' v'

def diagramBaseChangeCompIso
    {C : Type u} [Category.{v} C] [HasPullbacks C]
    {J : Type u'} [Category.{v'} J] {X Y Z : C} (F : J ⥤ Over Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hw : f ≫ g = h) :
    (F ⋙ Over.pullback g) ⋙ Over.pullback f ≅ F ⋙ Over.pullback h :=
  Functor.associator F (Over.pullback g) (Over.pullback f) ≪≫
    Functor.isoWhiskerLeft F ((Over.pullbackComp f g).symm ≪≫
      eqToIso (congrArg (fun k : X ⟶ Z => Over.pullback k) hw))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DiagramBaseChangeComposition

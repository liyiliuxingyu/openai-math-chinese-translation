import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.OpenEquality
import Mathlib.AlgebraicGeometry.RelativeGluing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 理想的下降 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdealDescent

noncomputable section

/-! 局部有向开覆盖上的相容理想层给出具体的概形粘合数据。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (C : X.OpenCover) [Category C.I₀] [C.LocallyDirected]

/-- 在有向开覆盖的每个过渡映射下都相等的局部理想层。 -/
structure IdealDescentData where
  ideal : ∀ i, (C.X i).IdealSheafData
  compatible : ∀ {i j} (f : i ⟶ j), (ideal j).comap (C.trans f) = ideal i

namespace IdealDescentData

variable {C} (D : IdealDescentData C)

/-- 覆盖的过渡映射可限制到典范闭子概形上。 -/
def transition {i j : C.I₀} (f : i ⟶ j) : (D.ideal i).subscheme ⟶ (D.ideal j).subscheme :=
  Scheme.IdealSheafData.subschemeMap (D.ideal i) (D.ideal j) (C.trans f)
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr (D.compatible f).le)

@[reassoc (attr := simp)]
theorem transition_inclusion {i j : C.I₀} (f : i ⟶ j) :
    D.transition f ≫ (D.ideal j).subschemeι = (D.ideal i).subschemeι ≫ C.trans f :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- 由于拉回后理想相等，过渡方块是笛卡儿方块。 -/
theorem transition_isPullback {i j : C.I₀} (f : i ⟶ j) :
    IsPullback (D.transition f) (D.ideal i).subschemeι (D.ideal j).subschemeι (C.trans f) := by
  apply IsPullback.flip
  apply isPullback_of_isClosedImmersion
  · exact (D.transition_inclusion f).symm
  · rw [(D.ideal j).ker_subschemeι, (D.ideal i).ker_subschemeι]
    exact D.compatible f

/-- 各局部闭子概形及其具体的过渡映射组成一个图表。 -/
def schemeFunctor : C.I₀ ⥤ Scheme.{u} where
  obj i := (D.ideal i).subscheme
  map f := D.transition f
  map_id i := by
    apply (cancel_mono (D.ideal i).subschemeι).mp
    simp only [IdealDescentData.transition_inclusion, Scheme.Cover.trans_id, Category.comp_id, Category.id_comp]
  map_comp f h := by
    apply (cancel_mono (D.ideal _).subschemeι).mp
    simp only [IdealDescentData.transition_inclusion, Category.assoc, transition_inclusion_assoc,
      Scheme.Cover.trans_comp]

/-- 相容理想给出相对概形粘合所用的等纤维图表。 -/
def relativeGluingData : C.RelativeGluingData where
  functor := D.schemeFunctor
  natTrans :=
    { app i := (D.ideal i).subschemeι
      naturality _ _ f := D.transition_inclusion f }
  equifibered _ _ f := D.transition_isPullback f

end IdealDescentData

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdealDescent

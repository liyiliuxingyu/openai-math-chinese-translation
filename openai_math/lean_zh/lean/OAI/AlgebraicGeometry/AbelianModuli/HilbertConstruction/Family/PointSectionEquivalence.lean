import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FamilyGroup.Operations
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 点与截面的等价 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.PointSectionEquivalence

noncomputable section

/-! 族在检验概形上的点恰好对应于该族的实际概形拉回上以单位对象为定义域的截面。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

variable {S : Scheme.{u}} (A T : Over S)

def familyPointSectionEquiv : (T ⟶ A) ≃ (𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj A) where
  toFun p := Over.homMk
    (pullback.lift p.left (𝟙 T.left) (p.w.trans (Category.id_comp T.hom).symm))
    (pullback.lift_snd _ _ _)
  invFun e := Over.homMk (e.left ≫ pullback.fst A.hom T.hom) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (e.left ≫ ((Over.pullback T.hom).obj A).hom) ≫ T.hom = T.hom
    rw [e.w]
    exact Category.id_comp _)
  left_inv p := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  right_inv e := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans e.w.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.PointSectionEquivalence

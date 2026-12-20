import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.BaseMapPullback
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 相等基态射的拉回投影 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EqualBasePullbackProjections

noncomputable section

/-! 相等的基态射诱导的比较映射保持到原族的投影。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem equalBasePullback_hom_fst {S T : Scheme.{u}} (A : Over S)
    (f g : T ⟶ S) (h : f = g) :
    (eqToIso (congrArg (fun b => (Over.pullback b).obj A) h)).hom.left ≫ pullback.fst A.hom g =
      pullback.fst A.hom f := by
  subst g
  change (𝟙 _ : pullback A.hom f ⟶ pullback A.hom f) ≫ pullback.fst A.hom f = _
  exact Category.id_comp _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EqualBasePullbackProjections

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.IsomorphismOpen
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.ParameterPoints
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同构条件的开参数子概形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IsomorphismOpenParameters

noncomputable section

/-! 在所有测试概形上，固有族态射的同构条件由一个实际的开参数子概形表示。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (M : Over S) {X Y : Over M.left}
variable [IsProper X.hom] [Flat X.hom] [IsProper Y.hom] [IsLocallyNoetherian Y.left]
variable (j : X ⟶ Y)

def isomorphismOpenParameter : Over S := Open.ParameterPoints.openParameterScheme M (HilbertConstruction.Over.IsomorphismOpen.overIsomorphismOpen j)

def isomorphismOpenParameterPointEquiv (T : Over S) :
    (T ⟶ isomorphismOpenParameter M j) ≃ {c : T ⟶ M // IsIso ((Over.pullback c.left).map j)} :=
  (Open.ParameterPoints.openParameterPointEquiv M (HilbertConstruction.Over.IsomorphismOpen.overIsomorphismOpen j) T).trans
    { toFun := fun c => ⟨c.val, (HilbertConstruction.Over.IsomorphismOpen.overIsomorphismOpen_pullback_iff j c.val.left).mpr c.property⟩
      invFun := fun c => ⟨c.val, (HilbertConstruction.Over.IsomorphismOpen.overIsomorphismOpen_pullback_iff j c.val.left).mp c.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IsomorphismOpenParameters

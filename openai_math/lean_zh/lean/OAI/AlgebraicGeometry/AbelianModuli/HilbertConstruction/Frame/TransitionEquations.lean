import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenFrame.Transitions
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.OpenFunctionUnits
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 转移方程 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.TransitionEquations

noncomputable section

/-! 公共开子集上的标架转移方程，以及沿开集的相等关系作传送的规则。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {X : Scheme.{u}} {ι : Type v} {U : ι → X.Opens} (D : OpenFrame.Transitions.OpenFrameTransitions U)

def FrameTransitionEquation (i j : ι) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j)
    (x : Γ(X, U i)) (y : Γ(X, U j)) : Prop :=
  X.presheaf.map (homOfLE hi).op x = (D.value V i j hi hj).val * X.presheaf.map (homOfLE hj).op y

theorem frameTransitionEquation_of_open_eq (i j : ι) {V W : X.Opens}
    (hi : V ≤ U i) (hj : V ≤ U j) (ki : W ≤ U i) (kj : W ≤ U j) (h : V = W)
    (x : Γ(X, U i)) (y : Γ(X, U j)) :
    FrameTransitionEquation D i j V hi hj x y ↔ FrameTransitionEquation D i j W ki kj x y := by
  subst W
  rfl

def FrameCompatible (x : (i : ι) → Γ(X, U i)) : Prop :=
  ∀ i j, FrameTransitionEquation D i j (U i ⊓ U j) inf_le_left inf_le_right (x i) (x j)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.TransitionEquations

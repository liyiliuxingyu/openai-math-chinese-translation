import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenFrame.Transitions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 逆标架的转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 将具体的转移单位求逆，得到逆线丛的余循环。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {X : Scheme.{u}} {ι : Type v} {U : ι → X.Opens} (D : OpenFrame.Transitions.OpenFrameTransitions U)

def OpenFrame.Transitions.OpenFrameTransitions.reciprocal : OpenFrame.Transitions.OpenFrameTransitions U where
  value V i j hi hj := D.value V j i hj hi
  restrict V W h i j hi hj := D.restrict V W h j i hj hi
  self := D.self
  comp V i j k hi hj hk :=
    (mul_comm _ _).trans (D.comp V k j i hk hj hi)

theorem OpenFrame.Transitions.OpenFrameTransitions.reciprocal_value (V : X.Opens) (i j : ι) (hi : V ≤ U i) (hj : V ≤ U j) :
    D.reciprocal.value V i j hi hj = (D.value V i j hi hj)⁻¹ :=
  (D.inverse V i j hi hj).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

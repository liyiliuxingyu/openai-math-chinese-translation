import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.OpenDiagram
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 开集交的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Family.OpenIntersectionPullback

noncomputable section

/-! 两个实际开子族的交就是它们在原族上的拉回，
在基概形上的范畴中也是如此。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

variable {S : Scheme} (X : Over S)

theorem familyOpenIntersection_isPullback (V W : X.left.Opens) :
    IsPullback (Affine.OpenDiagram.familyOpenMap X (show V ⊓ W ≤ V from inf_le_left))
      (Affine.OpenDiagram.familyOpenMap X (show V ⊓ W ≤ W from inf_le_right))
      (HilbertConstruction.Open.ParameterPoints.openParameterInclusion X V) (HilbertConstruction.Open.ParameterPoints.openParameterInclusion X W) := by
  apply IsPullback.of_map_of_faithful (Over.forget S)
  exact isPullback_opens_inf V W

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Family.OpenIntersectionPullback

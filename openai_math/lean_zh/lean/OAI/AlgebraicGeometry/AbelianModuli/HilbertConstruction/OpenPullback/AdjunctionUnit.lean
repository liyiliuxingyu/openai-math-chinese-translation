import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.PullbackSquare
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 伴随的单位 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.AdjunctionUnit.OpenPullbackSquare

noncomputable section

/-! 实际拉回的单位与到开子概形的限制相容。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Functor _root_.AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

theorem unit_square (M : Y.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).map
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
      (OpenModule.BaseChangeMate.OpenPullbackSquare.openBaseChangeMap f U).app ((Scheme.Modules.pullback f).obj M) =
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app (M.restrict U.ι) ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map
        ((OpenModule.PullbackSquare.OpenPullbackSquare.adjointPullbackSquare f U).hom.app M) := by
  have h := unit_mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U))
    (TwoSquare.mk _ _ _ _ (OpenModule.PullbackSquare.OpenPullbackSquare.adjointPullbackSquare f U).hom) M
  change _ ≫
    ((mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U))
      (TwoSquare.mk _ _ _ _ (OpenModule.PullbackSquare.OpenPullbackSquare.adjointPullbackSquare f U).hom)).natTrans).app _ = _ at h
  rw [OpenModule.PullbackSquare.OpenPullbackSquare.rightMate] at h
  exact h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.AdjunctionUnit.OpenPullbackSquare

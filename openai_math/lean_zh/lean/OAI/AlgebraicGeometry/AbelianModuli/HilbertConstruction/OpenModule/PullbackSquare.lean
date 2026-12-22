import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.BaseChangeMate
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 拉回方块 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.PullbackSquare.OpenPullbackSquare

noncomputable section

/-! 复合逆像的同构及其典范伴随对应态射。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Functor _root_.AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

/-- 由复合直像的同构得到的
左伴随方块。 -/
def adjointPullbackSquare :
    Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f ∣_ U) ≅
      Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι :=
  (conjugateIsoEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι))
    ((Scheme.Modules.restrictAdjunction U.ι).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)))).symm
    (BaseChangeMate.OpenPullbackSquare.pushforwardSquareIso f U)

/-- 典范限制映射是可逆拉回方块的伴随对应态射。 -/
theorem rightMate :
    (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U))
      (TwoSquare.mk _ _ _ _ (adjointPullbackSquare f U).hom)).natTrans =
        BaseChangeMate.OpenPullbackSquare.openBaseChangeMap f U := by
  let γ := TwoSquare.mk _ _ _ _ (BaseChangeMate.OpenPullbackSquare.pushforwardSquareIso f U).hom
  have h := iterated_mateEquiv_conjugateEquiv_symm
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U))
    (Scheme.Modules.restrictAdjunction U.ι)
    (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι) γ
  apply congrArg TwoSquare.natTrans
  apply (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U))).symm.injective
  rw [Equiv.symm_apply_apply]
  exact h.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.PullbackSquare.OpenPullbackSquare

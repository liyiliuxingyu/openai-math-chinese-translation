import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.FieldBaseChangeConstants
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.Support
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 基变换后的函数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian

noncomputable section

/-! 阿贝尔簇经任意基变换后所得概形上的整体函数均来自测试概形。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K] {g : ℕ} {T : Scheme.{u}}

theorem Schemes.AbelianScheme.pullback_globalFunctions_isIso (A : Schemes.AbelianScheme g (Spec (.of K)))
    (t : T ⟶ Spec (.of K)) : IsIso (A.pullback t).scheme.hom.appTop := by
  have : IsReduced A.scheme.left := A.reduced_overField
  have : ConnectedSpace A.scheme.left := A.connected_overField
  exact Proper.FieldBaseChangeConstants.properField_baseChange_globalFunctions_isIso A.scheme.hom η[A.scheme].left η[A.scheme].w
    (IsPullback.of_hasPullback A.scheme.hom t)

theorem Schemes.AbelianScheme.pullback_zero_globalFunctions_isIso (A : Schemes.AbelianScheme g (Spec (.of K)))
    (t : T ⟶ Spec (.of K)) : IsIso η[(A.pullback t).scheme].left.appTop := by
  have : IsIso (A.pullback t).scheme.hom.appTop := A.pullback_globalFunctions_isIso t
  exact Proper.FieldBaseChangeConstants.section_globalFunctions_isIso (A.pullback t).scheme.hom
    η[(A.pullback t).scheme].left η[(A.pullback t).scheme].w

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian

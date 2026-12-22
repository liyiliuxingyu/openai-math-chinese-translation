import Mathlib.AlgebraicGeometry.Pullbacks
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同构与整体正则函数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.IsoGlobalFunctions

noncomputable section

/-! 相对概形的同构保持其整体正则函数是否来自基底这一性质。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem overIso_appTop_isIso_iff {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) :
    IsIso X.hom.appTop ↔ IsIso Y.hom.appTop := by
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  have : IsIso e.hom.left.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.hom.left.op))
  have h : Y.hom.appTop ≫ e.hom.left.appTop = X.hom.appTop :=
    (Scheme.Hom.comp_appTop e.hom.left Y.hom).symm.trans (congrArg Scheme.Hom.appTop e.hom.w)
  rw [← h, isIso_comp_right_iff]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.IsoGlobalFunctions

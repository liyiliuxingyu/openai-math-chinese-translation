import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.MapRealizationIso
import Mathlib.CategoryTheory.Comma.Over.Pullback
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 由拉回恢复同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.PullbackRecoveredIso

noncomputable section

/-! 利用同构的笛卡儿实现，可判定基底上态射的实际拉回是同构。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

theorem isIso_overPullback_map_of_recovered_iso
    {C : Type u} [Category.{v} C] [HasPullbacks C] {S T : C}
    {X Y : Over S} (f : X ⟶ Y) (c : T ⟶ S) {X' Y' : Over T}
    (qX : X'.left ⟶ X.left) (qY : Y'.left ⟶ Y.left)
    (hX : IsPullback qX X'.hom X.hom c) (hY : IsPullback qY Y'.hom Y.hom c)
    (f' : X' ⟶ Y') [IsIso f'] (hw : f'.left ≫ qY = qX ≫ f.left) :
    IsIso ((Over.pullback c).map f) := by
  have : IsIso f'.left := (Over.forget T).map_isIso f'
  have hk := HilbertConstruction.Pullback.MapRealizationIso.isIso_pullback_map_of_isIso_realization X.hom Y.hom c f.left f.w
    qX qY X'.hom Y'.hom hX hY f'.left hw f'.w
  have he : ((Over.pullback c).map f).left =
      pullback.map X.hom c Y.hom c f.left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans f.w.symm) (by simp) := by
    apply pullback.hom_ext <;> simp [Over.pullback_map_left, pullback.map]
  have hleft : IsIso ((Over.pullback c).map f).left := (congrArg IsIso he).mpr hk
  have : IsIso ((Over.forget T).map ((Over.pullback c).map f)) := hleft
  exact isIso_of_reflects_iso ((Over.pullback c).map f) (Over.forget T)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.PullbackRecoveredIso

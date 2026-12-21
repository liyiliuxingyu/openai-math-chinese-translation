import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.ComparisonIsomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 方块图在函子作用后的比较同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MappedSquareComparisonIso

noncomputable section

/-! 若环境方块图的两个竖直态射都映为同构，则其比较态射也映为同构。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v u' v'

theorem isIso_mapped_pullbackLift_of_vert_isIso
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    {A B X Y : C} (f : A ⟶ B) (a : A ⟶ X) (b : B ⟶ Y) (g : X ⟶ Y)
    (h : f ≫ b = a ≫ g) [HasPullback b g] [PreservesLimit (cospan b g) F]
    [IsIso (F.map a)] [IsIso (F.map b)] : IsIso (F.map (pullback.lift f a h)) := by
  have hR : IsPullback (F.map f) (F.map a) (F.map b) (F.map g) :=
    IsPullback.of_vert_isIso ⟨by rw [← F.map_comp, ← F.map_comp, h]⟩
  exact Pullback.ComparisonIsomorphism.isIso_comparison_of_pullbacks _ _ _ _ _ _ hR ((IsPullback.of_hasPullback b g).map F)
    (F.map (pullback.lift f a h))
    (by rw [← F.map_comp, pullback.lift_fst])
    (by rw [← F.map_comp, pullback.lift_snd])

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MappedSquareComparisonIso

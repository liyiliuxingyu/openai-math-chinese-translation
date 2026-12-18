import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 族的分解 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.FamilyFactorization

noncomputable section

/-! 复合参数映射上的笛卡儿族可典范地经由
中间参数概形上的族分解。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C]
variable {X S T U P : C} (f : X ⟶ S) (t₁ : U ⟶ S) (t₂ : T ⟶ U)
variable [HasPullback f t₁] {a : P ⟶ X} {b : P ⟶ T}
variable (H : IsPullback a b f (t₂ ≫ t₁))

def cartesianFamilyFactorMap : P ⟶ pullback f t₁ :=
  pullback.lift a (b ≫ t₂) (by simpa only [Category.assoc] using H.w)

theorem cartesianFamilyFactorMap_fst :
    cartesianFamilyFactorMap f t₁ t₂ H ≫ pullback.fst f t₁ = a := pullback.lift_fst _ _ _

theorem cartesianFamilyFactorMap_snd :
    cartesianFamilyFactorMap f t₁ t₂ H ≫ pullback.snd f t₁ = b ≫ t₂ := pullback.lift_snd _ _ _

theorem cartesianFamilyFactorMap_isPullback :
    IsPullback (cartesianFamilyFactorMap f t₁ t₂ H) b (pullback.snd f t₁) t₂ := by
  have H' : IsPullback
      (cartesianFamilyFactorMap f t₁ t₂ H ≫ pullback.fst f t₁) b f (t₂ ≫ t₁) := by
    rw [cartesianFamilyFactorMap_fst]
    exact H
  exact H'.of_right (cartesianFamilyFactorMap_snd f t₁ t₂ H) (IsPullback.of_hasPullback f t₁)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.FamilyFactorization

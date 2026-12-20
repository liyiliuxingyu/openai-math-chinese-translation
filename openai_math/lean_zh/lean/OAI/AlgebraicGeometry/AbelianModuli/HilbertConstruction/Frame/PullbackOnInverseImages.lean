import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PulledBackFrameTransitions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 在逆像上的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在整个逆像开集上，拉回后的标架转移函数就是原正则函数沿结构态射的拉回。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem Frame.PullbackOnInverseImages.openSectionPullback_full (W : Y.Opens) (r : Γ(Y, W)) :
    Open.SectionPullback.openSectionPullback f W (f ⁻¹ᵁ W) le_rfl r = f.app W r :=
  ConcreteCategory.congr_hom (X.presheaf.map_id (.op (f ⁻¹ᵁ W))) (f.app W r)

theorem OpenFrame.Transitions.OpenFrameTransitions.pullback_value_on_preimage {ι : Type v} {U : ι → Y.Opens}
    (D : OpenFrame.Transitions.OpenFrameTransitions U) (W : Y.Opens) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j) :
    ((D.pullback f).value (f ⁻¹ᵁ W) i j ((TopologicalSpace.Opens.map f.base).monotone hi)
      ((TopologicalSpace.Opens.map f.base).monotone hj)).val = f.app W (D.value W i j hi hj).val := by
  have he := congrArg Units.val (D.pullbackUnit_eq_on f (f ⁻¹ᵁ W) i j
    ((TopologicalSpace.Opens.map f.base).monotone hi) ((TopologicalSpace.Opens.map f.base).monotone hj)
    W hi hj le_rfl)
  exact he.trans (Frame.PullbackOnInverseImages.openSectionPullback_full f W (D.value W i j hi hj).val)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

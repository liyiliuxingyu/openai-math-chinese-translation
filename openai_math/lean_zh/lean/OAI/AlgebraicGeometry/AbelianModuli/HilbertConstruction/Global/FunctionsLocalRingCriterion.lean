import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.RingPullbackMapDetection
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.FunctionsFromAffineFactorization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PointedFamilyFiberConnectedness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 函数的局部环判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.FunctionsLocalRingCriterion

noncomputable section

/-! 若存在一个截面，且在一切局部环基变换后整体函数均为常值，则在任意基概形上也有整体函数的常值性。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem affineMap_eq_of_localRingConstants {X S Y : Scheme.{u}} [IsAffine Y]
    (p : X ⟶ S) (x : S ⟶ X) (hx : x ≫ p = 𝟙 _)
    (h : ∀ (A : Type u) [CommRing A] [IsLocalRing A] (b : Spec (.of A) ⟶ S),
      IsIso (pullback.snd p b).appTop) (f : X ⟶ Y) : f = p ≫ x ≫ f := by
  apply Local.RingPullbackMapDetection.schemeMap_eq_of_localRingPullbacks p
  intro A _ _ b
  have := h A b
  let σ := PointedFamilyFiberConnectedness.schemeSectionBaseChange p x hx b
  have hσ : σ ≫ pullback.snd p b = 𝟙 _ := PointedFamilyFiberConnectedness.schemeSectionBaseChange_section p x hx b
  have e := FunctionsMapRigidity.affineMap_eq_of_globalFunctions_iso (pullback.snd p b) σ hσ (pullback.fst p b ≫ f)
  have hfst : σ ≫ pullback.fst p b = b ≫ x := pullback.lift_fst _ _ _
  rw [← Category.assoc σ, hfst, Category.assoc b, ← pullback.condition_assoc] at e
  exact e

theorem globalFunctions_isIso_of_localRingConstants {X S : Scheme.{u}}
    (p : X ⟶ S) (x : S ⟶ X) (hx : x ≫ p = 𝟙 _)
    (h : ∀ (A : Type u) [CommRing A] [IsLocalRing A] (b : Spec (.of A) ⟶ S),
      IsIso (pullback.snd p b).appTop) : IsIso p.appTop :=
  FunctionsFromAffineFactorization.globalFunctions_isIso_of_affinization_factorization p x hx
    (affineMap_eq_of_localRingConstants p x hx h X.toSpecΓ)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.FunctionsLocalRingCriterion

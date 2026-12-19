import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.ConnectedReducedConstants
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 约化纤维上的常值性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ReducedFiberConstants

noncomputable section

/-! 带截面且纤维几何连通、几何约化的固有族上，取值于仿射概形的映射在每个剩余域纤维上均为常值。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X S Y : Scheme.{u}}

theorem properConnectedReducedFamily_affineMap_residue (p : X ⟶ S)
    [UniversallyClosed p] [GeometricallyConnected p] [GeometricallyReduced p] (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 _)
    (f : X ⟶ Y) [IsAffine Y] (z : X) :
    X.fromSpecResidueField z ≫ f = X.fromSpecResidueField z ≫ (p ≫ σ ≫ f) := by
  let b := X.fromSpecResidueField z ≫ p
  let q : pullback p b ⟶ Spec (.of (X.residueField z)) := pullback.snd p b
  let j : pullback p b ⟶ X := pullback.fst p b
  have : UniversallyClosed q := inferInstanceAs (UniversallyClosed (pullback.snd p b))
  have : ConnectedSpace (pullback p b : Scheme.{u}) :=
    GeometricallyConnected.geometrically_connectedSpace b j q (.of_hasPullback p b)
  have : IsReduced (pullback p b) :=
    GeometricallyReduced.geometrically_isReduced b j q (.of_hasPullback p b)
  have hs : (b ≫ σ) ≫ p = (𝟙 _) ≫ b := by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]
  let s : Spec (.of (X.residueField z)) ⟶ pullback p b := pullback.lift (b ≫ σ) (𝟙 _) hs
  have hsq : s ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hsj : s ≫ j = b ≫ σ := pullback.lift_fst _ _ _
  have ha : X.fromSpecResidueField z ≫ p = (𝟙 _) ≫ b := (Category.id_comp b).symm
  let a : Spec (.of (X.residueField z)) ⟶ pullback p b :=
    pullback.lift (X.fromSpecResidueField z) (𝟙 _) ha
  have haq : a ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have haj : a ≫ j = X.fromSpecResidueField z := pullback.lift_fst _ _ _
  have H := Proper.ConnectedReducedConstants.properConnectedReduced_map_eq_constant q (j ≫ f) s hsq
  calc
    _ = a ≫ (j ≫ f) := by rw [← Category.assoc, haj]
    _ = a ≫ (q ≫ s ≫ (j ≫ f)) := congrArg (fun k => a ≫ k) H
    _ = b ≫ σ ≫ f := by
      rw [← Category.assoc a q, haq, Category.id_comp, ← Category.assoc s j, hsj, Category.assoc]
    _ = _ := Category.assoc _ _ _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ReducedFiberConstants

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian.AffineGluing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 仿射粘合的识别 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian

noncomputable section

/-! 粘合所得的态射在每个诺特仿射测试概形上都还原给定的映射，包括测试态射并非开浸入的情形。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] (D : AffineGluing.NoetherianAffineMapData X Y)

theorem AffineGluing.NoetherianAffineMapData.glue_affine {R : CommRingCat.{u}} [IsNoetherianRing R] (x : Spec R ⟶ X) :
    x ≫ D.glue = D.map x := by
  let C := X.affineOpenCover
  let E : (Spec R).OpenCover := C.openCover.pullback₁ x
  apply E.hom_ext
  intro i
  change C.I₀ at i
  let : IsNoetherianRing (C.X i) := AffineGluing.affineCoverCoordinateRing_noetherian X i
  let W := pullback x (C.f i)
  have : IsOpenImmersion (pullback.fst x (C.f i)) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (IsPullback.of_hasPullback x (C.f i)).flip (C.openCover.map_prop i)
  have : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion (pullback.fst x (C.f i))
  apply W.affineOpenCover.openCover.hom_ext
  intro k
  let := AffineGluing.affineCoverCoordinateRing_noetherian W k
  let a := W.affineOpenCover.f k ≫ pullback.fst x (C.f i)
  let b := W.affineOpenCover.f k ≫ pullback.snd x (C.f i)
  have he : a ≫ x = b ≫ C.f i := by
    change (W.affineOpenCover.f k ≫ pullback.fst x (C.f i)) ≫ x =
      (W.affineOpenCover.f k ≫ pullback.snd x (C.f i)) ≫ C.f i
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hc : C.f i ≫ D.glue = D.map (C.f i) := D.glue_chart i
  have h : (a ≫ x) ≫ D.glue = a ≫ D.map x := by
    rw [he, Category.assoc, hc, D.naturality, ← he, ← D.naturality]
  change W.affineOpenCover.f k ≫ (pullback.fst x (C.f i) ≫ (x ≫ D.glue)) =
    W.affineOpenCover.f k ≫ (pullback.fst x (C.f i) ≫ D.map x)
  exact (Category.assoc _ _ _).symm.trans
    ((Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian

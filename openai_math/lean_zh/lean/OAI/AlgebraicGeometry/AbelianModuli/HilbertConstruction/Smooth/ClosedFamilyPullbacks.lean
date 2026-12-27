import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.Families
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 闭族的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际由理想定义的族在给定的环境空间笛卡尔拉回下保持光滑性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem Closed.Families.FlatClosedFamily.pullbackAlong_smooth
    {S T : Scheme.{u}} {P : Over S} {Q : Over T}
    (F : Closed.Families.FlatClosedFamily P) [Smooth F.scheme.hom]
    (p : Q.left ⟶ P.left) (f : T ⟶ S) (h : IsPullback p Q.hom P.hom f) :
    Smooth (F.pullbackAlong p f h).scheme.hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (ClosedFamily.Transport.closedFamilyTransport_isPullback p f h F.ideal)
    (inferInstanceAs (Smooth F.scheme.hom))

theorem Closed.Families.FlatClosedFamily.affineProjectivePullback_smooth
    {T : Scheme.{u}} {n : ℕ} (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.projectiveSpaceOver T n)) [Smooth F.scheme.hom]
    {R : CommRingCat.{u}} (x : Spec R ⟶ T) : Smooth (F.affineProjectivePullback x).scheme.hom :=
  F.pullbackAlong_smooth (AffineProjective.Charts.affineProjectiveChartMap x n) x (AffineProjective.Charts.affineProjectiveChartMap_isPullback x n)

theorem RelativeProjective.Families.RelativeProjectiveHilbertFamily.affineFamily_smooth
    {T : Scheme.{u}} {n : ℕ} {P : Polynomial ℚ} (F : RelativeProjective.Families.RelativeProjectiveHilbertFamily T n P)
    [Smooth F.family.scheme.hom] {R : CommRingCat.{u}} (x : Spec R ⟶ T) :
    Smooth (F.affineFamily x).val.scheme.hom := F.family.affineProjectivePullback_smooth x

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

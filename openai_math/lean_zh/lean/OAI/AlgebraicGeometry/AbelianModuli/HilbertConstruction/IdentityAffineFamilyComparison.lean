import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.Pullbacks
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.PullbackRecoveryIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 恒等映射所给仿射族的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 相对射影闭族由恒等映射给出的仿射表示与原族本身典范同构，且此同构与其嵌入相容。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : CommRingCat.{u}} {n : ℕ} (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.projectiveSpaceOver (Spec R) n))

def Closed.Families.FlatClosedFamily.identityAffineFamilyMap : (F.affineProjectivePullback (𝟙 _)).scheme.left ⟶ F.scheme.left :=
  (F.ideal.comapIso (AffineProjective.Charts.affineProjectiveChartMap (𝟙 _) n)).hom ≫
    Limits.pullback.snd (AffineProjective.Charts.affineProjectiveChartMap (𝟙 _) n) F.ideal.subschemeι

theorem Closed.Families.FlatClosedFamily.identityAffineFamilyMap_isPullback :
    IsPullback F.identityAffineFamilyMap (F.affineProjectivePullback (𝟙 _)).scheme.hom F.scheme.hom (𝟙 _) :=
  ClosedFamily.Transport.closedFamilyTransport_isPullback (AffineProjective.Charts.affineProjectiveChartMap (𝟙 _) n) (𝟙 _)
    (AffineProjective.Charts.affineProjectiveChartMap_isPullback (𝟙 _) n) F.ideal

instance Closed.Families.FlatClosedFamily.identityAffineFamilyMap_isIso : IsIso F.identityAffineFamilyMap :=
  F.identityAffineFamilyMap_isPullback.isIso_fst_of_isIso

def Closed.Families.FlatClosedFamily.identityAffineFamilyIso : (F.affineProjectivePullback (𝟙 _)).scheme ≅ F.scheme :=
  Over.isoMk (asIso F.identityAffineFamilyMap)
    (F.identityAffineFamilyMap_isPullback.w.trans (Category.comp_id _))

theorem Closed.Families.FlatClosedFamily.identityAffineFamilyIso_embedding :
    F.identityAffineFamilyIso.hom.left ≫ F.inclusion.left =
      (F.affineProjectivePullback (𝟙 _)).inclusion.left ≫ AffineProjective.Charts.affineProjectiveChartMap (𝟙 _) n :=
  ClosedFamily.PullbackRecoveryIso.closedFamilyTransport_embedding F.ideal (AffineProjective.Charts.affineProjectiveChartMap (𝟙 _) n)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Canonical.ProjectiveSectionData
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.External.TensorBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 表示的张量扭转 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective

noncomputable section

/-! 已有的原生乘积表示的 O(1) 线丛是两个嵌入线丛的
外张量积。这个公式与表示的实际基变换
在每个基底上都相容。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
universe u
variable {S T : Scheme.{u}} {X Y : Over S}
variable (P : ProjectivePresentations.ProjectivePresentation X) (Q : ProjectivePresentations.ProjectivePresentation Y)

def ProjectivePresentations.ProjectivePresentation.productTwistingBundleIso :
    (P.product Q).ampleLineBundle.sheaf ≅ (Graph.ExternalTensorBundle.externalTensorBundle P.ampleLineBundle Q.ampleLineBundle).sheaf :=
  (P.canonicalSectionData.product Q.canonicalSectionData).twistingIso

def ProjectivePresentations.ProjectivePresentation.baseChangeTwistingBundleIso (f : T ⟶ S) :
    (P.baseChange f).ampleLineBundle.sheaf ≅
      (P.ampleLineBundle.pullback (CategoryTheory.Limits.pullback.fst X.hom f)).sheaf :=
  (P.canonicalSectionData.baseChange f).twistingIso

def ProjectivePresentations.ProjectivePresentation.graphTwistingBundleIso [IsSeparated Y.hom] (p : X ⟶ Y) :
    (P.graph Q p).ampleLineBundle.sheaf ≅
      (P.ampleLineBundle.tensor (Q.ampleLineBundle.pullback p.left)).sheaf :=
  (P.canonicalSectionData.graph Q.canonicalSectionData p).twistingIso

def ProjectivePresentations.ProjectivePresentation.productBaseChangeTwistingBundleIso (f : T ⟶ S) :
    ((P.baseChange f).product (Q.baseChange f)).ampleLineBundle.sheaf ≅
      ((P.product Q).ampleLineBundle.pullback (Graph.FamilyNaturality.overProductBaseChangeMap f X Y)).sheaf := by
  let X' := (Over.pullback f).obj X
  let Y' := (Over.pullback f).obj Y
  let L := P.ampleLineBundle
  let M := Q.ampleLineBundle
  exact (P.baseChange f).productTwistingBundleIso (Q.baseChange f) ≪≫
    Tensor.Bifunctor.tensorModuleMapIso
      ((Scheme.Modules.pullback (fst X' Y').left).mapIso (P.baseChangeTwistingBundleIso f))
      ((Scheme.Modules.pullback (snd X' Y').left).mapIso (Q.baseChangeTwistingBundleIso f)) ≪≫
    (External.TensorBaseChange.externalTensorBundle_baseChangeIso f L M).symm ≪≫
      (Scheme.Modules.pullback (Graph.FamilyNaturality.overProductBaseChangeMap f X Y)).mapIso (P.productTwistingBundleIso Q).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective

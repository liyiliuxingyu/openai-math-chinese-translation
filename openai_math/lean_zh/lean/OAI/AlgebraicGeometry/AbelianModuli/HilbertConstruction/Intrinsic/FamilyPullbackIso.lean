import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.FamilyTestPoints
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族的拉回同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.FamilyPullbackIso

noncomputable section

/-! 内蕴 Hilbert 族的具体笛卡儿方块给出它在
每个检验概形上的典范概形拉回同构。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

def nativeFamilyPullbackIso
    {S : Scheme.{u}} (A : Over S) {T U : Over S}
    (a : U ⟶ T) (F : HilbertScheme.Presentations.Hilbert.Functor.Family A T) :
    FamilyTestPoints.nativeFamilyOver A U (HilbertScheme.Presentations.Hilbert.Functor.pullbackFamily A a F) ≅
      (Over.pullback a.left).obj (FamilyTestPoints.nativeFamilyOver A T F) := by
  let H := (HilbertScheme.Presentations.Hilbert.Functor.family_isPullback A a F.val).flip
  exact Over.isoMk H.isoPullback H.isoPullback_hom_snd

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.FamilyPullbackIso

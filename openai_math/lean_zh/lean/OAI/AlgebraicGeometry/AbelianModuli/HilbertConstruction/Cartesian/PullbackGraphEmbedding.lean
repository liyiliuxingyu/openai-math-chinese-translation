import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.PullbackReembedding
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.ProjectedGraphRecovery
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 拉回图嵌入 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.PullbackGraphEmbedding

noncomputable section

/-! 将基变换后的乘积嵌入传递到任意指定的笛卡儿环境模型中，并与范畴拉回作精确比较。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

variable {S T : Scheme.{u}} {A B P : Over S} {Q : Over T}
variable (p : Q.left ⟶ P.left) (f : T ⟶ S) (hp : IsPullback p Q.hom P.hom f)
variable (j : A ⊗ B ⟶ P)

def cartesianPullbackGraphEmbedding :
    (Over.pullback f).obj A ⊗ (Over.pullback f).obj B ⟶ Q :=
  Pullback.ProjectedGraphRecovery.pullbackProductEmbedding f j ≫ (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).inv

instance cartesianPullbackGraphEmbedding_closed [IsClosedImmersion j.left] :
    IsClosedImmersion (cartesianPullbackGraphEmbedding p f hp j).left := by
  have : IsClosedImmersion (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).inv.left :=
    Grassmann.ProjectivePresentation.overIso_closedImmersion (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).symm
  change IsClosedImmersion ((Pullback.ProjectedGraphRecovery.pullbackProductEmbedding f j).left ≫ (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).inv.left)
  infer_instance

theorem cartesianPullbackGraphEmbedding_comp :
    cartesianPullbackGraphEmbedding p f hp j ≫ (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).hom =
      Pullback.ProjectedGraphRecovery.pullbackProductEmbedding f j := by
  simp only [cartesianPullbackGraphEmbedding, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.PullbackGraphEmbedding

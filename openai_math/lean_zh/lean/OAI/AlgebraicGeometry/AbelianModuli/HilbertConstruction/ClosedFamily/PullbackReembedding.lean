import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.PullbackRecoveryIso
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Reembedding
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.PresentationBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 重新嵌入拉回的族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 经环境概形拉回的典范同构重新嵌入由逆像理想给出的族，恰好恢复范畴论意义下实际的基变换族。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S T : Scheme.{u}} {P : Over S} {Q : Over T}
variable (F : Closed.Families.FlatClosedFamily P) (p : Q.left ⟶ P.left) (f : T ⟶ S) (hp : IsPullback p Q.hom P.hom f)

local instance ClosedFamily.PullbackReembedding.familyCartesianAmbientClosed : IsClosedImmersion (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).hom.left :=
  Grassmann.ProjectivePresentation.overIso_closedImmersion (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp)

theorem Closed.Families.FlatClosedFamily.pullbackAlong_reembedIso :
    (F.pullbackAlong p f hp).reembed (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).hom = F.baseChange f := by
  have : IsIso (F.pullbackAlongIso p f hp).hom.left :=
    inferInstanceAs (IsIso ((Over.forget T).map (F.pullbackAlongIso p f hp).hom))
  apply Closed.Families.FlatClosedFamily.ext
  change ((F.pullbackAlong p f hp).inclusion.left ≫ (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).hom.left).ker =
    F.ideal.comap (pullback.fst P.hom f)
  have he := congrArg Over.Hom.left (F.pullbackAlongIso_inclusion p f hp)
  change (F.pullbackAlongIso p f hp).hom.left ≫ ((Over.pullback f).map F.inclusion).left =
    (F.pullbackAlong p f hp).inclusion.left ≫ (ClosedFamily.PullbackRecoveryIso.cartesianAmbientOverIso p f hp).hom.left at he
  rw [← he, Scheme.Hom.ker_comp_of_isIso]
  have hk := Graph.FamilyBaseChange.closedImmersion_ker_baseChange (Graph.FamilyBaseChange.overPullback_map_isPullback_flip f F.inclusion)
  change ((Over.pullback f).map F.inclusion).left.ker = F.ideal.comap (pullback.fst P.hom f)
  exact hk.trans (congrArg (fun I => I.comap (pullback.fst P.hom f)) F.ideal.ker_subschemeι)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

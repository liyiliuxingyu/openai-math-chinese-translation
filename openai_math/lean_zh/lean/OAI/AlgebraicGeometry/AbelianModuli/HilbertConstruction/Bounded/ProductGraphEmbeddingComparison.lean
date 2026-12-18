import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.ProductEmbeddingTwisting
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.GraphTwistingInvariance
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.EmbeddedMorphismFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 乘积图像嵌入的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在每个测试概形上，有界态射参数概形的内在笛卡儿积嵌入所满足的
希尔伯特条件，恰好是利用基变换后的各射影表示
的乘积计算得到的条件。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
universe u

local instance Bounded.ProductGraphEmbeddingComparison.comparisonPullbackFlat {S T : Scheme.{u}} (f : T ⟶ S) (X : Over S) [Flat X.hom] :
    Flat ((Over.pullback f).obj X).hom := inferInstanceAs (Flat (CategoryTheory.Limits.pullback.snd X.hom f))

local instance Bounded.ProductGraphEmbeddingComparison.comparisonPullbackFinitePresentation {S T : Scheme.{u}} (f : T ⟶ S) (X : Over S)
    [LocallyOfFinitePresentation X.hom] : LocallyOfFinitePresentation ((Over.pullback f).obj X).hom :=
  inferInstanceAs (LocallyOfFinitePresentation (CategoryTheory.Limits.pullback.snd X.hom f))

local instance Bounded.ProductGraphEmbeddingComparison.comparisonPullbackSeparated {S T : Scheme.{u}} (f : T ⟶ S) (X : Over S) [IsSeparated X.hom] :
    IsSeparated ((Over.pullback f).obj X).hom :=
  inferInstanceAs (IsSeparated (CategoryTheory.Limits.pullback.snd X.hom f))

variable {S T : Scheme.{u}} {X Y : Over S}
variable [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsSeparated Y.hom]
variable (P : Projective.ProjectivePresentations.ProjectivePresentation X) (Q : Projective.ProjectivePresentations.ProjectivePresentation Y)

theorem Projective.ProjectivePresentations.ProjectivePresentation.relativeProductGraph_hilbertPolynomial_iff
    (f : T ⟶ S) (R : Polynomial ℚ) (p : (Over.pullback f).obj X ⟶ (Over.pullback f).obj Y) :
    Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding f (P.product Q).embedding) R p ↔
      Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial ((P.baseChange f).product (Q.baseChange f)).embedding R p :=
  Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial.iff_of_twistingIso
    (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding f (P.product Q).embedding)
    ((P.baseChange f).product (Q.baseChange f)).embedding
    (P.relativeProductEmbeddingTwistingIso Q f) R p

theorem Projective.ProjectivePresentations.ProjectivePresentation.boundedProductGraph_mem_iff (R : Polynomial ℚ) (T : Over S)
    (p : (Over.pullback T.hom).obj X ⟶ (Over.pullback T.hom).obj Y) :
    p ∈ (Bounded.EmbeddedMorphismFunctor.boundedEmbeddedMorphismSubfunctor (P.product Q).embedding R).obj (Opposite.op T) ↔
      Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial ((P.baseChange T.hom).product (Q.baseChange T.hom)).embedding R p :=
  P.relativeProductGraph_hilbertPolynomial_iff Q T.hom R p

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

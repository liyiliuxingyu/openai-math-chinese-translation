import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.PointedFieldPullbackDetection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 有界保基点映射的内在检测 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.IntrinsicBoundedPointedDetection

noncomputable section

/-! 固定的诺特阿贝尔族经任意换基后，若各保基点映射的实际图像具有同一个希尔伯特多项式，则可通过向域值点的拉回检测这些映射本身。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u

local instance nativePointedPullbackFlat {S T : Scheme.{u}} (f : T ⟶ S) (X : Over S) [Flat X.hom] :
    Flat ((Over.pullback f).obj X).hom := inferInstanceAs (Flat (Limits.pullback.snd X.hom f))
local instance nativePointedPullbackFP {S T : Scheme.{u}} (f : T ⟶ S) (X : Over S)
    [LocallyOfFinitePresentation X.hom] : LocallyOfFinitePresentation ((Over.pullback f).obj X).hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd X.hom f))
local instance nativePointedPullbackSeparated {S T : Scheme.{u}} (f : T ⟶ S) (X : Over S) [IsSeparated X.hom] :
    IsSeparated ((Over.pullback f).obj X).hom := inferInstanceAs (IsSeparated (Limits.pullback.snd X.hom f))

theorem relativeNativeBoundedPointedMap_eq_of_fieldPullbacks
    {S : Scheme.{u}} [IsNoetherian S] {g h n : ℕ}
    (A : Abelian.Schemes.AbelianScheme g S) (B : Abelian.Schemes.AbelianScheme h S)
    (j : A.scheme ⊗ B.scheme ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) [IsClosedImmersion j.left]
    (P : Polynomial ℚ) (T : Over S)
    (f q : (A.pullback T.hom).scheme ⟶ (B.pullback T.hom).scheme)
    (hf : η[(A.pullback T.hom).scheme] ≫ f = η[(B.pullback T.hom).scheme])
    (hq : η[(A.pullback T.hom).scheme] ≫ q = η[(B.pullback T.hom).scheme])
    (hpf : Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding T.hom j) P f)
    (hpq : Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding T.hom j) P q)
    (h : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ T.left),
      (Over.pullback s).map f = (Over.pullback s).map q) : f = q := by
  let f' : Bounded.PointedMapParameters.BoundedFamilyPointedMap j P T := ⟨⟨f, hpf⟩, hf⟩
  let q' : Bounded.PointedMapParameters.BoundedFamilyPointedMap j P T := ⟨⟨q, hpq⟩, hq⟩
  exact congrArg (fun z : Bounded.PointedMapParameters.BoundedFamilyPointedMap j P T => z.val.val)
    (Bounded.PointedFieldPullbackDetection.boundedPointedMap_eq_of_fieldPullbacks A B j P f' q' h)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.IntrinsicBoundedPointedDetection

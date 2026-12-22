import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.IsomorphismUniversalPoints
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 参数分类映射的忠实性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ParameterClassifierFaithfulness

noncomputable section

/-! 若子参数上的分类映射的底层映射能恢复环境空间上的单射分类映射，则该分类映射也是单射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe v u

theorem parameterClassifier_injective {C : Type u} [Category.{v} C] {T W M : C}
    (i : W ⟶ M) [Mono i] {F Z : Type v} (φ : (T ⟶ M) → F) (hφ : Function.Injective φ)
    (f : (T ⟶ W) → Z) (ψ : Z → F) (h : ∀ c, ψ (f c) = φ (c ≫ i)) : Function.Injective f := by
  intro c d hcd
  apply (cancel_mono i).mp
  apply hφ
  exact (h c).symm.trans ((congrArg ψ hcd).trans (h d))

theorem boundedAbelianIsoParameter_point_injective
    {S : Scheme.{u}} [IsNoetherian S] {g h n : ℕ}
    (A : Abelian.Schemes.AbelianScheme g S) (B : Abelian.Schemes.AbelianScheme h S)
    (j : A.scheme ⊗ B.scheme ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) [IsClosedImmersion j.left]
    (P : Polynomial ℚ) (T : Over S) :
    Function.Injective (fun c : T ⟶ Bounded.IsoParameters.boundedAbelianIsoParameter A B j P =>
      (Bounded.IsoParameters.boundedAbelianIsoParameterPointEquiv A B j P T c).val.val.val) := by
  intro c d h
  apply (Bounded.IsoParameters.boundedAbelianIsoParameterPointEquiv A B j P T).injective
  exact Subtype.ext (Subtype.ext (Subtype.ext h))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ParameterClassifierFaithfulness

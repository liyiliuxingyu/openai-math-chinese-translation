import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BoundedModuli.IsomorphismFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 米田点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BoundedModuli.YonedaPoints

noncomputable section

/-! 对米田分类映射求值即得到底层完整同构的特化。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

theorem boundedFamilyLevelIso_yoneda_point
    {S : Scheme.{u}} {g N n : ℕ} {δ : Fin g → ℕ}
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)
    (j : A.abelian.scheme ⊗ B.abelian.scheme ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) [IsClosedImmersion j.left]
    (P : Polynomial ℚ) {T M : Over S} (e : IsomorphismFunctor.BoundedFamilyLevelIso A B j P M) (c : T ⟶ M) :
    (((yonedaEquiv (F := IsomorphismFunctor.boundedFamilyLevelIsoFunctor A B j P)).symm e).app (.op T) c).val =
      Moduli.Isomorphisms.LevelPreservingIso.atParameterPoint A B c e.val := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BoundedModuli.YonedaPoints

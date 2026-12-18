import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.PolarizedLevelIntersection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 参数概形的包含映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BoundedModuli.ParameterInclusion

noncomputable section

/-! 联合有界轨迹的包含映射是基底上的参数概形范畴中的单态射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

theorem boundedPolarizedLevelIsoParameterInclusion_mono
    {S : Scheme.{u}} [IsNoetherian S] {g N n : ℕ} [NeZero N] {δ : Fin g → ℕ}
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)
    (j : A.abelian.scheme ⊗ B.abelian.scheme ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) [IsClosedImmersion j.left]
    (P : Polynomial ℚ) : Mono (Bounded.PolarizedLevelIntersection.boundedPolarizedLevelIsoParameterInclusion A B j P) :=
  Functor.mono_of_mono_map (Over.forget S)
    (inferInstanceAs (Mono (Bounded.PolarizedLevelIntersection.boundedPolarizedLevelIsoParameterInclusion A B j P).left))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BoundedModuli.ParameterInclusion

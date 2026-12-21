import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 正合列中的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian.FiniteExact

/-! 在诺特系数环上，若一对正合映射两端的模有限生成，则中间的模也有限生成。 -/

universe u

theorem noetherian_finite_of_exact {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    [Module.Finite R M] [Module.Finite R P] (h : Function.Exact f g) : Module.Finite R N := by
  have : IsNoetherian R N :=
    isNoetherian_of_range_eq_ker f g (LinearMap.exact_iff.mp h).symm
  infer_instance

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian.FiniteExact

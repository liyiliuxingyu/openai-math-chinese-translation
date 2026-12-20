import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.ExtDimensionShift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 模的 Ext -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ModuleExt

/-!

# 诺特环上有限生成模之间的 `Ext` 模有限生成

-/

/- 为 HilbertConstruction 作了局部改写，使用默认的精化设置。 -/

universe v u

variable (R : Type u) [CommRing R]

open _root_.CategoryTheory Abelian

instance ModuleCat.finite_ext [Small.{v} R] [IsNoetherianRing R] (N M : ModuleCat.{v} R)
    [Module.Finite R N] [Module.Finite R M] (i : ℕ) : Module.Finite R (Ext N M i) := by
  induction i generalizing N with
  | zero => exact Module.Finite.equiv (Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv).symm
  | succ n ih =>
    obtain ⟨N, _, _, _, _, f, surjf⟩ := Module.exists_finite_presentation R N
    let exac := LinearMap.shortExact_shortComplexKer surjf
    exact Module.Finite.of_surjective (exac.extClass.precompOfLinear R M (add_comm 1 n))
      (HilbertConstruction.Module.ExtDimensionShift.precomp_extClass_surjective_of_projective_X₂ M exac n)

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ModuleExt

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 短复形的维数平衡 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ShortComplexDimensionBalance

noncomputable section

/-! 秩与零度定理和核的具体商空间给出短复形中的维数平衡关系。 -/
open _root_.CategoryTheory
universe u

theorem shortComplex_dimension_balance {K : Type u} [Field K]
    (S : ShortComplex (ModuleCat.{u} K))
    [Module.Finite K S.X₁] [Module.Finite K S.X₂] :
    Module.finrank K S.X₂ = Module.finrank K S.homology +
      Module.finrank K (LinearMap.range S.f.hom) +
      Module.finrank K (LinearMap.range S.g.hom) := by
  have hf := S.f.hom.finrank_range_add_finrank_ker
  have hc := S.moduleCatToCycles.finrank_range_add_finrank_ker
  have hg := S.g.hom.finrank_range_add_finrank_ker
  have hq := (LinearMap.range S.moduleCatToCycles).finrank_quotient_add_finrank
  have hh := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  change Module.finrank K S.homology =
    Module.finrank K (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) at hh
  have hk : LinearMap.ker S.moduleCatToCycles = LinearMap.ker S.f.hom :=
    LinearMap.ker_codRestrict _ _ _
  have hkdim := congrArg (fun P : Submodule K S.X₁ => Module.finrank K P) hk
  omega

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ShortComplexDimensionBalance

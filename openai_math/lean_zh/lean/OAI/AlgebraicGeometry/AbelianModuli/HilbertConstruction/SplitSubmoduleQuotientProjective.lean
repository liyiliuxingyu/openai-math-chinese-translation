import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Projection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 以分裂子模为模取商的投射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SplitSubmoduleQuotientProjective

noncomputable section

/-! 投射模对其直和项取商，所得的模仍是投射模。 -/
universe u v

theorem quotient_projective_of_submodule_retraction
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Projective R M]
    (P : Submodule R M) (r : M →ₗ[R] P) (hr : r.comp P.subtype = LinearMap.id) :
    Module.Projective R (M ⧸ P) := by
  have hc : IsCompl P r.ker := LinearMap.isCompl_of_proj (fun x => LinearMap.congr_fun hr x)
  have : Module.Projective R r.ker := Module.Projective.of_split r.ker.subtype
    (r.ker.projectionOnto P hc.symm) (Submodule.projectionOnto_comp_subtype hc.symm)
  exact Module.Projective.of_equiv (P.quotientEquivOfIsCompl r.ker hc).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SplitSubmoduleQuotientProjective

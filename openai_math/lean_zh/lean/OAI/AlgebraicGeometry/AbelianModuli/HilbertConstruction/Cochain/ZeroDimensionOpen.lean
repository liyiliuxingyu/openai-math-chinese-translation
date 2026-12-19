import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cochain.ScalarExtensionKernel
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ProjectiveKernelOpen
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 零次上同调维数有界的开集 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cochain.ZeroDimensionOpen

noncomputable section

/-! 非负次有限投射复形的零次上同调维数在一个由矩阵定义的开集上有界。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (C : CochainComplex (ModuleCat.{u} Γ(S, ⊤)) ℕ)
variable [Module.Finite Γ(S, ⊤) (C.X 0)] [Module.Projective Γ(S, ⊤) (C.X 0)]
variable [Module.Finite Γ(S, ⊤) (C.X 1)] [Module.Projective Γ(S, ⊤) (C.X 1)]

def cochainZeroDimensionOpen (d : ℕ) : S.Opens :=
  HilbertConstruction.Finite.ProjectiveKernelOpen.finiteProjectiveKernelDimensionOpen (C.d 0 1).hom d

theorem cochainZeroDimensionOpen_field_point {K : Type u} [Field K]
    (c : Spec (.of K) ⟶ S) (d : ℕ) :
    (letI := c.appTop.hom.toAlgebra;
      Set.range c ⊆ (cochainZeroDimensionOpen C d : Set S) ↔
        Module.finrank Γ(Spec (.of K), ⊤)
          ((ScalarExtensionKernel.cochainScalarExtension C Γ(Spec (.of K), ⊤)).homology 0) ≤ d) := by
  let := c.appTop.hom.toAlgebra
  exact (HilbertConstruction.Finite.ProjectiveKernelOpen.finiteProjectiveKernelDimensionOpen_field_point c (C.d 0 1).hom d).trans
    (congrArg (fun n : ℕ => n ≤ d)
      (ScalarExtensionKernel.cochainScalarExtensionZeroKernelEquiv C Γ(Spec (.of K), ⊤)).finrank_eq).to_iff.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cochain.ZeroDimensionOpen

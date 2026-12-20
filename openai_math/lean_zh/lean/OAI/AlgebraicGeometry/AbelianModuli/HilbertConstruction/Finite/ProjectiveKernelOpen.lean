import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ProjectiveKernelMatrix
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Matrix.KernelDimensionOpen
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 投射模映射的核所确定的开集 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ProjectiveKernelOpen

noncomputable section

/-! 有限生成投射模之间的映射的核维数在概形上定义具体的开集，对每个域值点均有所预期的判据。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}
variable {M N : Type u} [AddCommGroup M] [Module Γ(X, ⊤) M]
variable [AddCommGroup N] [Module Γ(X, ⊤) N]
variable [Module.Finite Γ(X, ⊤) M] [Module.Projective Γ(X, ⊤) M]
variable [Module.Finite Γ(X, ⊤) N] [Module.Projective Γ(X, ⊤) N]

def finiteProjectiveKernelDimensionOpen (f : M →ₗ[Γ(X, ⊤)] N) (d : ℕ) : X.Opens :=
  Matrix.KernelDimensionOpen.matrixKernelDimensionOpen (ProjectiveKernelMatrix.finiteProjectiveKernelMatrix f) d

theorem finiteProjectiveKernelDimensionOpen_field_point {K : Type u} [Field K]
    (c : Spec (.of K) ⟶ X) (f : M →ₗ[Γ(X, ⊤)] N) (d : ℕ) :
    (letI := c.appTop.hom.toAlgebra;
      Set.range c ⊆ (finiteProjectiveKernelDimensionOpen f d : Set X) ↔
        Module.finrank Γ(Spec (.of K), ⊤) (f.baseChange Γ(Spec (.of K), ⊤)).ker ≤ d) := by
  let := c.appTop.hom.toAlgebra
  have h := Matrix.KernelDimensionOpen.matrixKernelDimensionOpen_field_point c (ProjectiveKernelMatrix.finiteProjectiveKernelMatrix f) d
  have he := (ProjectiveKernelMatrix.finiteProjectiveKernelMatrixBaseChangeEquiv f Γ(Spec (.of K), ⊤)).finrank_eq
  exact h.trans (congrArg (fun n : ℕ => n ≤ d) he).to_iff.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ProjectiveKernelOpen

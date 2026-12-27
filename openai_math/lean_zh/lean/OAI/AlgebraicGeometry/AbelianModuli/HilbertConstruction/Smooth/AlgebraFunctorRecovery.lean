import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.AlgebraFunctorModel
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 代数函子的恢复 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth

noncomputable section

/-! 恢复所得的代数函子与原代数图表自然同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v w

variable {R : Type u} [CommRing R] {J : Type v} [Category.{w} J]
variable {A : J ⥤ CommAlgCat.{u} R} (M : AlgebraFunctorModel.SmoothAlgebraFunctorModel R A)

def AlgebraFunctorModel.SmoothAlgebraFunctorModel.recoveryIso : A ≅ M.algebraFunctor ⋙ AlgebraTensorFunctor.algebraTensorFunctor M.coefficients R :=
  NatIso.ofComponents (fun i => CommAlgCat.isoMk (M.recovery i)) (fun {i j} f => by
    apply CommAlgCat.hom_ext
    ext x
    exact M.recovery_naturality ⟨i, j, f⟩ x)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth

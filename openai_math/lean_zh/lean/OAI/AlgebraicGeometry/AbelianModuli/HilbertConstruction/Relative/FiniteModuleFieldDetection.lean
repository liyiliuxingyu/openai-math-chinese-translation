import OAI.AlgebraicGeometry.HilbertScheme.Presentations.ResidueFieldDetection
import Mathlib.LinearAlgebra.TensorProduct.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 用域检测有限模 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.FiniteModuleFieldDetection

noncomputable section

/-! 设一个模在某个代数上有限生成。若沿底环的所有域值换基所得的模都为零，则原模为零。 -/

open scoped TensorProduct

universe u

theorem finiteAlgebraModule_subsingleton_of_fieldTensors
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [Module.Finite S M]
    (h : ∀ (K : Type u) [Field K] [Algebra R K], Subsingleton (K ⊗[R] M)) : Subsingleton M := by
  apply HilbertScheme.Presentations.ResidueFieldDetection.finiteModule_subsingleton_of_residueFields S M
  intro p
  let K := p.asIdeal.ResidueField
  have : IsScalarTower R S K := inferInstance
  have : Subsingleton (K ⊗[R] M) := h K
  exact (TensorProduct.mapOfCompatibleSMul_surjective S R R K M).subsingleton

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.FiniteModuleFieldDetection

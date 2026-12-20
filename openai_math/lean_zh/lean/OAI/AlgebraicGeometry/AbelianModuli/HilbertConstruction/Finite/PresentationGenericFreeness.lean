import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.LinearAlgebra.Basis.VectorSpace
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 有限表示情形下的一般自由性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.PresentationGenericFreeness

noncomputable section

/- 改编自 Openness 中关于有限表示情形下一般自由性的论证，仅保留其代数方面的依赖。 -/

open scoped TensorProduct

theorem exists_nonzero_free_localization
    (R M : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    ∃ r : R, r ≠ 0 ∧
      Module.Free (Localization.Away r) (LocalizedModule.Away r M) := by
  let K := FractionRing R
  let f : M →ₗ[R] K ⊗[R] M := TensorProduct.mk R K M 1
  have : IsLocalizedModule (nonZeroDivisors R) f := by
    dsimp [f, K]
    infer_instance
  have : Module.Free K (K ⊗[R] M) := by
    change Module.Free (FractionRing R) (FractionRing R ⊗[R] M)
    infer_instance
  obtain ⟨r, hr, hfree, _⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers
      (nonZeroDivisors R) f K
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, hfree⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.PresentationGenericFreeness

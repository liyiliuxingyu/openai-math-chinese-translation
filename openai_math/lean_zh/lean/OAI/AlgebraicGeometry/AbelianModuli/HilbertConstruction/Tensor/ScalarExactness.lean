import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Extension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 标量扩张与正合性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ScalarExactness

noncomputable section

/-! 底层张量复形的正合性等价于标量扩张后在新系数上的正合性。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u
variable {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B)

theorem restrictScalars_shortComplex_exact_iff (S : ShortComplex (ModuleCat.{u} B)) :
    (S.map (ModuleCat.restrictScalars f)).Exact ↔ S.Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

theorem tensor_shortComplex_exact_iff_native (S : ShortComplex (ModuleCat.{u} R)) :
    letI : Algebra R B := f.toAlgebra
    (S.map (Module.TensorFunctor.ModuleTensorFunctor.tensor B)).Exact ↔ (S.map (ModuleCat.extendScalars f)).Exact := by
  let : Algebra R B := f.toAlgebra
  exact (ShortComplex.exact_iff_of_iso (S.mapNatIso (Extension.TensorExtension.iso f))).trans
    (restrictScalars_shortComplex_exact_iff f (S.map (ModuleCat.extendScalars f)))

theorem tensor_exactAt_iff_native (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    letI : Algebra R B := f.toAlgebra
    (Module.TensorFunctor.ModuleTensorFunctor.complex B C).ExactAt q ↔
      (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ)).obj C).ExactAt q := by
  let : Algebra R B := f.toAlgebra
  change ((C.sc q).map (Module.TensorFunctor.ModuleTensorFunctor.tensor B)).Exact ↔
    ((C.sc q).map (ModuleCat.extendScalars f)).Exact
  exact tensor_shortComplex_exact_iff_native f (C.sc q)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ScalarExactness

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.RingHom.FaithfullyFlat
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 忠实平坦标量扩张与正合性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FaithfulScalarExactness

noncomputable section

/-! 沿忠实平坦环同态的原生标量扩张反映正合性，
其中也包括来自仿射概形截面的典范同构。 -/

open _root_.CategoryTheory

universe u

theorem native_scalar_exact_iff_of_faithfullyFlat
    {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) (hf : f.FaithfullyFlat) (S : ShortComplex (ModuleCat.{u} R)) :
    (S.map (ModuleCat.extendScalars f)).Exact ↔ S.Exact := by
  let : Algebra R A := f.toAlgebra
  have : Module.FaithfullyFlat R A := hf
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact R A S.f.hom S.g.hom

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FaithfulScalarExactness

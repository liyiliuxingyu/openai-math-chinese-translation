import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Extension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量复形的同调比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.TensorHomologyComparison

noncomputable section

/-! 限制到基系数后，内蕴标量扩张与底层张量复形的同调相同。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u

def nativeTensorHomologyComparisonIso
    {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B)
    (D : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    letI : Algebra R B := f.toAlgebra
    (ModuleCat.restrictScalars.{u} f).obj
      ((((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ)).obj D).homology q) ≅
        (Module.TensorFunctor.ModuleTensorFunctor.complex B D).homology q := by
  let : Algebra R B := f.toAlgebra
  let C := ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ)).obj D
  exact ((C.sc q).mapHomologyIso (ModuleCat.restrictScalars.{u} f)).symm ≪≫
    HomologicalComplex.homologyMapIso ((Tensor.Extension.TensorExtension.complexIso f).app D) q

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.TensorHomologyComparison

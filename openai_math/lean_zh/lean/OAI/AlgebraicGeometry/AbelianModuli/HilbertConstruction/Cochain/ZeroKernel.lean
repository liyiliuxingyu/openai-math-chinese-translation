import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 首个微分的核 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cochain.ZeroKernel

noncomputable section

/-! 非负次复形的零次上同调是首个微分的核，拟同构给出相应的实际线性同构。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

variable {R : Type u} [CommRing R]

def cochainZeroCyclesIso (C : CochainComplex (ModuleCat.{v} R) ℕ) :
    C.cycles 0 ≅ ModuleCat.of R (C.d 0 1).hom.ker :=
  C.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫ (C.sc' 0 0 1).moduleCatCyclesIso

def cochainZeroHomologyKernelEquiv (C : CochainComplex (ModuleCat.{v} R) ℕ) :
    C.homology 0 ≃ₗ[R] (C.d 0 1).hom.ker :=
  (C.isoHomologyπ₀.symm ≪≫ cochainZeroCyclesIso C).toLinearEquiv

def cochainZeroKernelEquivOfQuasiIso {C D : CochainComplex (ModuleCat.{v} R) ℕ}
    (φ : C ⟶ D) [QuasiIsoAt φ 0] : (C.d 0 1).hom.ker ≃ₗ[R] (D.d 0 1).hom.ker :=
  (cochainZeroHomologyKernelEquiv C).symm.trans
    ((isoOfQuasiIsoAt φ 0).toLinearEquiv.trans (cochainZeroHomologyKernelEquiv D))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cochain.ZeroKernel

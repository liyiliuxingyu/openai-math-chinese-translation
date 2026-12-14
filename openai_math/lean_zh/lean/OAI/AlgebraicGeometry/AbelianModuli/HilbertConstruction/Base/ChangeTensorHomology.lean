import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.BaseChangeComplex
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.TensorFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.QuasiIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 基变换与张量复形的同调 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Base.ChangeTensorHomology

noncomputable section

/-! 实际的 B 线性基变换复形限制标量后的同调与底层 R 线性张量复形的同调典范同构。若系数映射满射，则可将这种限制标量后的同构提升为 B 线性等价。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped TensorProduct
universe u
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

def moduleBaseChangeRestrictionIso :
    Module.TensorFunctor.ModuleTensorFunctor.tensor (R := R) B ≅
      Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeFunctor R B ⋙ ModuleCat.restrictScalars (algebraMap R B) := by
  refine NatIso.ofComponents (fun M => ModuleCat.isoMk (Iso.refl _) ?_) ?_
  · intro r
    ext z
    change B ⊗[R] M at z
    change (algebraMap R B r) • z = r • z
    exact IsScalarTower.algebraMap_smul B r z
  · intro M N f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext b m
    rfl

def baseChangeTensorHomologyIso (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    (ModuleCat.restrictScalars (algebraMap R B)).obj
      ((((Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeFunctor R B).mapHomologicalComplex (.up ℕ)).obj C).homology q) ≅
        (Module.TensorFunctor.ModuleTensorFunctor.complex B C).homology q := by
  let BC := ((Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeFunctor R B).mapHomologicalComplex (.up ℕ)).obj C
  let e := Functor.mapHomologicalComplexCompIso
    (moduleBaseChangeRestrictionIso (R := R) (B := B)).symm (.up ℕ)
  exact ((BC.sc q).mapHomologyIso (ModuleCat.restrictScalars (algebraMap R B))).symm ≪≫
    HomologicalComplex.homologyMapIso (e.app C) q

def restrictedModuleIsoLinearEquiv
    (f : R →+* B) (hf : Function.Surjective f) {M N : ModuleCat.{u} B}
    (e : (ModuleCat.restrictScalars f).obj M ≅ (ModuleCat.restrictScalars f).obj N) :
    M ≃ₗ[B] N where
  toFun x := e.hom x
  invFun y := e.inv y
  left_inv := e.toLinearEquiv.left_inv
  right_inv := e.toLinearEquiv.right_inv
  map_add' := e.toLinearEquiv.map_add
  map_smul' b x := by
    obtain ⟨r, rfl⟩ := hf b
    exact e.toLinearEquiv.map_smul r x

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Base.ChangeTensorHomology

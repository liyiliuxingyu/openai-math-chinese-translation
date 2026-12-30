import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CoefficientUnitLogarithms
import Mathlib.LinearAlgebra.Dual.Basis
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 可逆元对数导数的余法坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ConormalUnitLogCoordinates

noncomputable section

/-! 利用有限余法基，可将实际的对数导数展开为切坐标与
常方向对数导数的乘积之和。此恒等式使用关于系数
线性的导子坐标。 -/

open scoped BigOperators

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (B : Type*) [CommRing B] [Algebra k B]

def coefficientCovector (l : V →ₗ[k] k) : V →ₗ[k] B :=
  (Algebra.linearMap k B).comp l

theorem coefficientCovector_apply (l : V →ₗ[k] k) (v : V) :
    coefficientCovector B l v = algebraMap k B (l v) := rfl

variable {I : Type*} [Fintype I] (b : Module.Basis I k V)

theorem coefficientCovector_basis_sum (f : V →ₗ[k] B) :
    ∑ i, f (b i) • coefficientCovector B (b.coord i) = f := by
  classical
  apply b.ext
  intro j
  simp [coefficientCovector, Module.Basis.coord_apply, Finsupp.single_apply]

def derivationUnitLogCoefficientLinear (u : Bˣ) : Derivation k B B →ₗ[B] B where
  toFun d := CoefficientUnitLogarithms.coefficientUnitLog d u
  map_add' d e := by
    change (d u.val + e u.val) * _ = _
    exact add_mul _ _ _
  map_smul' c d := by
    change (c * d u.val) * (u⁻¹).val = c * (d u.val * (u⁻¹).val)
    exact mul_assoc _ _ _

def conormalUnitLogCoordinate
    (F : Derivation k B B ≃ₗ[B] (V →ₗ[k] B)) (u : Bˣ) (i : I) : B :=
  CoefficientUnitLogarithms.coefficientUnitLog (F.symm (coefficientCovector B (b.coord i))) u

theorem coefficientUnitLog_conormal_expansion
    (F : Derivation k B B ≃ₗ[B] (V →ₗ[k] B)) (u : Bˣ) (d : Derivation k B B) :
    CoefficientUnitLogarithms.coefficientUnitLog d u = ∑ i, F d (b i) * conormalUnitLogCoordinate B b F u i := by
  let L := (derivationUnitLogCoefficientLinear B u).comp F.symm.toLinearMap
  have h := congrArg L (coefficientCovector_basis_sum B b (F d))
  rw [map_sum] at h
  simp only [map_smul] at h
  have hr : L (F d) = CoefficientUnitLogarithms.coefficientUnitLog d u :=
    congrArg (fun e => CoefficientUnitLogarithms.coefficientUnitLog e u) (F.symm_apply_apply d)
  exact hr.symm.trans h.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ConormalUnitLogCoordinates

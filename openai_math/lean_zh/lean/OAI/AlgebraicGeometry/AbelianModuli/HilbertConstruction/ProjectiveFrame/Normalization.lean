import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveFrame.ScalarRigidity
import Mathlib.LinearAlgebra.Pi
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 归一化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveFrame.Normalization

noncomputable section

/-! 在任意交换基环上，每个实际的射影标架都有一个显式可逆的线性
归一化，将附加向量映为
全一向量，将各基直线映为相应的坐标直线。 -/
open scoped Classical
universe u v w
variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
variable {κ : Type w} [Fintype κ] (b : Module.Basis κ R V)
variable (v : V) (hu : ∀ k, IsUnit (b.repr v k))

def projectiveFrameNormalization : V ≃ₗ[R] (κ → R) :=
  b.equivFun.trans (LinearEquiv.piCongrRight fun k =>
    (LinearEquiv.smulOfUnit ((hu k).unit⁻¹) : R ≃ₗ[R] R))

theorem projectiveFrameNormalization_additional :
    projectiveFrameNormalization b v hu v = fun _ => (1 : R) := by
  funext k
  change (↑((hu k).unit⁻¹) : R) * b.repr v k = 1
  exact (congrArg (fun a : R => (↑((hu k).unit⁻¹) : R) * a)
    (hu k).unit_spec.symm).trans (Units.inv_mul (hu k).unit)

theorem projectiveFrameNormalization_basis (i k : κ) :
    projectiveFrameNormalization b v hu (b i) k =
      if i = k then (↑((hu k).unit⁻¹) : R) else 0 := by
  change (↑((hu k).unit⁻¹) : R) * b.repr (b i) k = _
  rw [b.repr_self_apply]
  split_ifs
  · exact mul_one _
  · exact mul_zero _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveFrame.Normalization

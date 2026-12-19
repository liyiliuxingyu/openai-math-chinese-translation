import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Matrix.ChartBaseChange
import Mathlib.LinearAlgebra.Pi
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 坐标置换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.CoordinatePermutations

noncomputable section

/-! 对每个系数环统一地置换环境空间的坐标。 -/

universe u v

/-- 置换通过按逆置换重新编排指标作用于函数。 -/
def chartFunctionPermutation (R : Type u) [CommRing R] {ι : Type*} (τ : Equiv.Perm ι) :
    (ι → R) ≃ₗ[R] (ι → R) where
  toFun f i := f (τ.symm i)
  invFun f i := f (τ i)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 环境空间的坐标置换作用于商坐标图的两个直和项。 -/
def chartCoordinatePermutation (R : Type u) [CommRing R] {k l : ℕ}
    (τ : Equiv.Perm (Fin k ⊕ Fin l)) :
    ((Fin k → R) × (Fin l → R)) ≃ₗ[R] ((Fin k → R) × (Fin l → R)) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin l) R R).symm.trans
    ((chartFunctionPermutation R τ).trans (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin l) R R))

theorem chartCoordinatePermutation_fst (R : Type u) [CommRing R] {k l : ℕ}
    (τ : Equiv.Perm (Fin k ⊕ Fin l)) (x : (Fin k → R) × (Fin l → R)) (i : Fin k) :
    (chartCoordinatePermutation R τ x).1 i = Sum.elim x.1 x.2 (τ.symm (Sum.inl i)) := rfl

theorem chartCoordinatePermutation_snd (R : Type u) [CommRing R] {k l : ℕ}
    (τ : Equiv.Perm (Fin k ⊕ Fin l)) (x : (Fin k → R) × (Fin l → R)) (i : Fin l) :
    (chartCoordinatePermutation R τ x).2 i = Sum.elim x.1 x.2 (τ.symm (Sum.inr i)) := rfl

/-- 坐标置换与任意标量扩张可交换。 -/
theorem chartCoordinatePermutation_naturality {R : Type u} {B : Type v} [CommRing R] [CommRing B]
    (φ : R →+* B) {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))
    (x : (Fin k → R) × (Fin l → R)) :
    Matrix.ChartBaseChange.chartPairMap φ k l (chartCoordinatePermutation R τ x) =
      chartCoordinatePermutation B τ (Matrix.ChartBaseChange.chartPairMap φ k l x) := by
  apply Prod.ext
  · funext i
    change φ (Sum.elim x.1 x.2 (τ.symm (Sum.inl i))) =
      Sum.elim (fun j => φ (x.1 j)) (fun j => φ (x.2 j)) (τ.symm (Sum.inl i))
    cases τ.symm (Sum.inl i) <;> rfl
  · funext i
    change φ (Sum.elim x.1 x.2 (τ.symm (Sum.inr i))) =
      Sum.elim (fun j => φ (x.1 j)) (fun j => φ (x.2 j)) (τ.symm (Sum.inr i))
    cases τ.symm (Sum.inr i) <;> rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.CoordinatePermutations

import Mathlib.RingTheory.Trace.Defs
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 代数的迹 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Normalized.AlgebraTrace

noncomputable section

/-! 将有限自由代数的迹除以其可逆的秩，就得到结构代数映射的一个显式线性收缩。 -/
universe u v

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

def normalizedAlgebraTrace (u : Rˣ) : A →ₗ[R] R := (↑u⁻¹ : R) • Algebra.trace R A

theorem normalizedAlgebraTrace_algebraMap {n : ℕ} (b : Module.Basis (Fin n) R A)
    (u : Rˣ) (hu : (u : R) = n) (r : R) :
    normalizedAlgebraTrace (A := A) u (algebraMap R A r) = r := by
  change (↑u⁻¹ : R) * Algebra.trace R A (algebraMap R A r) = r
  rw [Algebra.trace_algebraMap_of_basis b, Fintype.card_fin, nsmul_eq_mul, ← hu, ← mul_assoc]
  simp

theorem normalizedAlgebraTrace_one {n : ℕ} (b : Module.Basis (Fin n) R A)
    (u : Rˣ) (hu : (u : R) = n) : normalizedAlgebraTrace (A := A) u 1 = 1 := by
  simpa only [map_one] using normalizedAlgebraTrace_algebraMap b u hu 1

theorem normalizedAlgebraTrace_comp_algebraLinearMap {n : ℕ} (b : Module.Basis (Fin n) R A)
    (u : Rˣ) (hu : (u : R) = n) :
    (normalizedAlgebraTrace (A := A) u).comp (Algebra.linearMap R A) = LinearMap.id := by
  apply LinearMap.ext
  intro r
  exact normalizedAlgebraTrace_algebraMap b u hu r

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Normalized.AlgebraTrace

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PrimeOrderPrimeCongruence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.PrimeDepth
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.CoprimeUnitCongruence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 素数阶情形的同余 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 对每个至少为三的水平，都有一个仅依赖于该水平的素数，其任意次幂都整除每个素数阶极化自同构与恒等自同构之差。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))

theorem PolarizationData.PolarizedAbelianWithFullLevel.primeOrder_difference_allPowers (hN : 3 ≤ N) :
    ∃ q : ℕ, q.Prime ∧ ∀ (e : Moduli.Isomorphisms.LevelPreservingIso A A) (p : ℕ), p.Prime →
      e.endRingUnit.val ^ p = 1 → ∀ k : ℕ, ∃ d : A.abelian.EndRing,
        (q ^ k) • d = e.endRingUnit.val - 1 := by
  obtain ⟨q, r, hq, hr, hsize, hd⟩ := Level.PrimeDepth.level_exists_prime_depth N hN
  refine ⟨q, hq, fun e p hp he k => ?_⟩
  have : IsAddTorsionFree A.abelian.EndRing := Polarized.HomTorsionFree.polarized_addHom_isAddTorsionFree A A.abelian
  obtain ⟨x, hx⟩ := e.endRingUnit_congruence
  have hcong : ∃ y : A.abelian.EndRing, (q ^ r) • y = e.endRingUnit.val - 1 := by
    refine ⟨(N / q ^ r) • x, ?_⟩
    rw [← mul_smul, Nat.mul_div_cancel' hd]
    exact hx
  exact PrimeOrderPrimeCongruence.primeOrder_primeCongruence_allPowers e.endRingUnit.val p q r hp hq hr hsize he hcong k

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

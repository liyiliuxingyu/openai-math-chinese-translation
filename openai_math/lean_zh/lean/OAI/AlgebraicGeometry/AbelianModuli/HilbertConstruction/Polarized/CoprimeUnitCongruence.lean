import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoprimeFiniteOrderCongruence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.AutomorphismFiniteOrder
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.UnitCongruence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.HomTorsionFree
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 互素情形下单位的同余 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 当一个极化自同构的有限阶与水平互素时，它在自同态环中的实际同余关系可以加强至模该水平的每一个正整数次幂的同余关系。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))

theorem Moduli.Isomorphisms.LevelPreservingIso.endRingUnit_coprime_allPowers (e : Moduli.Isomorphisms.LevelPreservingIso A A)
    (n : ℕ) (hn : e.endRingUnit.val ^ n = 1) (hcop : n.Coprime N) (hN : N ≠ 0) (k : ℕ) :
    ∃ d : A.abelian.EndRing, (N ^ k) • d = e.endRingUnit.val - 1 := by
  have : IsAddTorsionFree A.abelian.EndRing := Polarized.HomTorsionFree.polarized_addHom_isAddTorsionFree A A.abelian
  exact CoprimeFiniteOrderCongruence.coprime_finiteOrder_congruence_allPowers e.endRingUnit.val N n hN hcop hn
    e.endRingUnit_congruence k

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

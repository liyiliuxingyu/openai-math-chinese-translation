import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PrimeDivisibleDifferenceVanishing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.RigidityPrimeReduction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 代数闭域上的刚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 水平数至少为三时，代数闭域上每个实际的保持极化和满水平结构的自同构都是恒等映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))

theorem Moduli.Isomorphisms.LevelPreservingIso.eq_refl_overAlgClosed (e : Moduli.Isomorphisms.LevelPreservingIso A A) (hN : 3 ≤ N) :
    e = Moduli.Isomorphisms.LevelPreservingIso.refl A := by
  by_contra he
  obtain ⟨q, f, hq, hf, hdiv⟩ := e.nontrivial_implies_prime_divisible_difference A hN he
  exact hf (f.difference_zero_of_allPowers A q hq.two_le hdiv)

theorem Level.RigidityOverClosed.polarizedAutomorphisms_subsingleton_overAlgClosed (hN : 3 ≤ N) :
    Subsingleton (Moduli.Isomorphisms.LevelPreservingIso A A) :=
  ⟨fun e d => (e.eq_refl_overAlgClosed A hN).trans (d.eq_refl_overAlgClosed A hN).symm⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

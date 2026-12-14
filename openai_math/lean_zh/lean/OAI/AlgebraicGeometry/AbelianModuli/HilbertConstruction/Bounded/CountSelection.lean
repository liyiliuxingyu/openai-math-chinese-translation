import Mathlib.Algebra.BigOperators.Fin
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 选取指定数量的对象 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.CountSelection

noncomputable section

/-! 只要有限多个箱子的容量之和足够大，就可以从这些箱子中
选出指定数目的对象。 -/
open scoped BigOperators

theorem exists_bounded_counts_with_sum {n : ℕ} (a : Fin n → ℕ) (k : ℕ)
    (hk : k ≤ ∑ i, a i) : ∃ b : Fin n → ℕ, (∀ i, b i ≤ a i) ∧ ∑ i, b i = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    exact ⟨a, fun _ => le_rfl, by simp [hk0]⟩
  | succ n ih =>
    let c := min (a 0) k
    have htail : k - c ≤ ∑ i : Fin n, a i.succ := by
      rw [Fin.sum_univ_succ] at hk
      dsimp [c]
      omega
    obtain ⟨b, hb, hsum⟩ := ih (fun i => a i.succ) (k - c) htail
    refine ⟨Fin.cons c b, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact min_le_left _ _
      · exact hb j
    · rw [Fin.sum_univ_succ]
      change c + ∑ i, b i = k
      rw [hsum]
      exact Nat.add_sub_of_le (min_le_right _ _)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.CountSelection

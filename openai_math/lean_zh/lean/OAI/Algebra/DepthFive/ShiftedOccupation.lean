import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335
namespace ShiftedOccupation

/-- 从一条路径的平移量中减去另一条路径的平移量后所得的整数占据数。 -/
def signedSource {ι σ : Type*} [DecidableEq σ]
    (M : ι × σ → ℕ) (sign : ι → ℤ) (p q : ι → σ) (x : ι × σ) : ℤ :=
  (M x : ℤ) + sign x.1 * ((if x.2 = p x.1 then 1 else 0) -
    (if x.2 = q x.1 then 1 else 0))

/-- 转换为自然数占据数。若所有带符号分量均非负，则此转换精确无损。 -/
def source {ι σ : Type*} [DecidableEq σ]
    (M : ι × σ → ℕ) (sign : ι → ℤ) (p q : ι → σ) : ι × σ → ℕ :=
  fun x => (signedSource M sign p q x).toNat

lemma source_cast {ι σ : Type*} [DecidableEq σ]
    (M : ι × σ → ℕ) (sign : ι → ℤ) (p q : ι → σ)
    (h : ∀ x, 0 ≤ signedSource M sign p q x) (x : ι × σ) :
    (source M sign p q x : ℤ) = signedSource M sign p q x :=
  Int.toNat_of_nonneg (h x)

lemma source_unique {ι σ : Type*} [DecidableEq σ]
    (M : ι × σ → ℕ) (sign : ι → ℤ) (p q : ι → σ)
    (N : ι × σ → ℕ)
    (hN : ∀ x, (N x : ℤ) = signedSource M sign p q x) :
    N = source M sign p q := by
  funext x
  rw [source, ← hN x]
  simp

/-- 整数平移有效，当且仅当存在自然数值的源占据数。 -/
lemma exists_source_iff {ι σ : Type*} [DecidableEq σ]
    (M : ι × σ → ℕ) (sign : ι → ℤ) (p q : ι → σ) :
    (∃ N : ι × σ → ℕ, ∀ x, (N x : ℤ) = signedSource M sign p q x) ↔
      ∀ x, 0 ≤ signedSource M sign p q x := by
  constructor
  · rintro ⟨N, hN⟩ x
    rw [← hN x]
    positivity
  · intro h
    exact ⟨source M sign p q, source_cast M sign p q h⟩

/-- 即使尚未要求平移有效，两条路径的贡献在每层也已相互抵消。 -/
lemma signedSource_layer_sum {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : ι × σ → ℕ) (sign : ι → ℤ) (p q : ι → σ) (t : ι) :
    (∑ a : σ, signedSource M sign p q (t, a)) = ∑ a : σ, (M (t, a) : ℤ) := by
  simp [signedSource, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- 有效平移后的自然数占据数在每层的总和都保持不变。 -/
lemma source_layer_sum {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : ι × σ → ℕ) (sign : ι → ℤ) (p q : ι → σ)
    (h : ∀ x, 0 ≤ signedSource M sign p q x) (t : ι) :
    (∑ a : σ, source M sign p q (t, a)) = ∑ a : σ, M (t, a) := by
  have he : (∑ a : σ, (source M sign p q (t, a) : ℤ)) =
      ∑ a : σ, (M (t, a) : ℤ) := by
    simp_rw [source_cast M sign p q h]
    exact signedSource_layer_sum M sign p q t
  exact_mod_cast he

/-- 特别地，对于按整层作出的任意划分，双次数的两个分量均保持不变。 -/
lemma source_layers_sum {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : ι × σ → ℕ) (sign : ι → ℤ) (p q : ι → σ)
    (h : ∀ x, 0 ≤ signedSource M sign p q x) (layers : Finset ι) :
    (∑ t ∈ layers, ∑ a : σ, source M sign p q (t, a)) =
      ∑ t ∈ layers, ∑ a : σ, M (t, a) := by
  apply Finset.sum_congr rfl
  intro t ht
  exact source_layer_sum M sign p q h t

end ShiftedOccupation
end Problem335

end

end OAI

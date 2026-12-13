import OAI.Algebra.DepthFive.OperatorRank
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem335

/-- 每侧只需一个变量，即可显式给出任意双次数的单项式。 -/
theorem exists_bidegree_exponent {σ : Type*} (isV : σ → Bool)
    (v u : σ) (hv : isV v = true) (hu : isV u = false) (a b : ℕ) :
    ∃ d : σ →₀ ℕ, Finsupp.weight (bidegreeWeight isV) d = (a, b) := by
  refine ⟨Finsupp.single v a + Finsupp.single u b, ?_⟩
  simp [map_add, Finsupp.weight_single, bidegreeWeight, hv, hu]

/-- 受限算子的矩阵所用的有限指数指标子类型非空。 -/
theorem nonempty_bidegree_exponents {σ : Type*} (isV : σ → Bool)
    (v u : σ) (hv : isV v = true) (hu : isV u = false) (a b : ℕ) :
    Nonempty {d : σ →₀ ℕ // Finsupp.weight (bidegreeWeight isV) d = (a, b)} := by
  obtain ⟨d, hd⟩ := exists_bidegree_exponent isV v u hv hu a b
  exact ⟨⟨d, hd⟩⟩

/-- 只要两组各含一个变量，双次数子模就包含
非零多项式。 -/
theorem exists_ne_zero_mem_bidegree {σ K : Type*} [CommSemiring K] [Nontrivial K]
    (isV : σ → Bool) (v u : σ) (hv : isV v = true) (hu : isV u = false)
    (a b : ℕ) :
    ∃ p : MvPolynomial σ K, p ∈ bidegreeSubmodule isV a b ∧ p ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_bidegree_exponent isV v u hv hu a b
  refine ⟨MvPolynomial.monomial d 1, ?_, ?_⟩
  · exact MvPolynomial.isWeightedHomogeneous_monomial (bidegreeWeight isV) d 1 hd
  · simp

/-- 源和目标齐次空间的非平凡性。 -/
theorem bidegreeSubmodule_nontrivial {σ K : Type*} [CommSemiring K] [Nontrivial K]
    (isV : σ → Bool) (v u : σ) (hv : isV v = true) (hu : isV u = false)
    (a b : ℕ) : Nontrivial (bidegreeSubmodule (K := K) isV a b) := by
  obtain ⟨p, hp, hne⟩ := exists_ne_zero_mem_bidegree (K := K) isV v u hv hu a b
  refine ⟨⟨⟨p, hp⟩, 0, ?_⟩⟩
  intro heq
  exact hne (congrArg Subtype.val heq)

/-- 秩比较中约去的源空间维数严格为正。 -/
theorem bidegreeSubmodule_finrank_pos {σ K : Type*} [Finite σ] [Field K]
    (isV : σ → Bool) (v u : σ) (hv : isV v = true) (hu : isV u = false)
    (a b : ℕ) : 0 < Module.finrank K (bidegreeSubmodule (K := K) isV a b) := by
  let := bidegreeSubmodule_nontrivial (K := K) isV v u hv hu a b
  exact Module.finrank_pos

end Problem335

end

end OAI

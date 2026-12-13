import OAI.Algebra.DepthFive.OperatorRank
import OAI.Algebra.DepthFive.HomogeneousSpaceDimension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335

universe u v

/-- 将有限指数向量拆分成微分坐标与乘法坐标。 -/
def splitBidegreeExponents {σ : Type u} [Fintype σ] (side : σ → Bool) :
    (σ →₀ ℕ) ≃ ({i : σ // side i = true} →₀ ℕ) ×
      ({i : σ // side i = false} →₀ ℕ) := by
  classical
  refine {
    toFun := fun m => (m.subtypeDomain (fun i => side i = true),
      m.subtypeDomain (fun i => side i = false))
    invFun := fun p => Finsupp.equivFunOnFinite.symm (fun i =>
      if h : side i = true then p.1 ⟨i, h⟩ else p.2 ⟨i, by simpa using h⟩)
    left_inv := ?_
    right_inv := ?_ }
  · intro m
    ext i
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    split <;> rfl
  · intro p
    apply Prod.ext
    · ext i
      simp [i.property]
    · ext i
      simp [i.property]

/-- 双次数是由限制后的两个指数向量的总次数构成的有序对。 -/
theorem weight_splitBidegreeExponents {σ : Type u} [Fintype σ]
    (side : σ → Bool) (m : σ →₀ ℕ) :
    Finsupp.weight (bidegreeWeight side) m =
      ((splitBidegreeExponents side m).1.degree,
       (splitBidegreeExponents side m).2.degree) := by
  classical
  have hs (p : σ → Prop) [DecidablePred p] :
      (∑ i : Subtype p, m i) = ∑ i, if p i then m i else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) _).symm
  apply Prod.ext
  · simp [Finsupp.weight_apply, Finsupp.sum_fintype, Finsupp.degree_eq_sum,
      splitBidegreeExponents, bidegreeWeight, Prod.fst_sum, hs]
    apply Finset.sum_congr rfl
    intro i _
    cases side i <;> simp
  · simp [Finsupp.weight_apply, Finsupp.sum_fintype, Finsupp.degree_eq_sum,
      splitBidegreeExponents, bidegreeWeight, Prod.snd_sum, hs]
    apply Finset.sum_congr rfl
    intro i _
    cases side i <;> simp

/-- 固定双次数的纤维是两个通常次数纤维的乘积。 -/
def bidegreeFinsuppExponentsEquiv {σ : Type u} [Fintype σ] (side : σ → Bool) (a b : ℕ) :
    {m : σ →₀ ℕ // Finsupp.weight (bidegreeWeight side) m = (a, b)} ≃
      {m : {i : σ // side i = true} →₀ ℕ // m.degree = a} ×
      {m : {i : σ // side i = false} →₀ ℕ // m.degree = b} :=
  ((splitBidegreeExponents side).subtypeEquiv
    (p := fun m => Finsupp.weight (bidegreeWeight side) m = (a, b))
    (q := fun p : ({i : σ // side i = true} →₀ ℕ) ×
      ({i : σ // side i = false} →₀ ℕ) => p.1.degree = a ∧ p.2.degree = b)
    (by
      intro m
      constructor
      · intro h
        exact Prod.mk.inj ((weight_splitBidegreeExponents side m).symm.trans h)
      · rintro ⟨h1, h2⟩
        exact (weight_splitBidegreeExponents side m).trans (Prod.ext h1 h2))).trans
      (Equiv.subtypeProdEquivProd
        (p := fun m : {i : σ // side i = true} →₀ ℕ => m.degree = a)
        (q := fun m : {i : σ // side i = false} →₀ ℕ => m.degree = b))

/-- 双次数单项式的计数可按两组变量分别进行。 -/
theorem card_bidegree_finsupp_exponents {σ : Type u} [Fintype σ]
    (side : σ → Bool) (a b : ℕ) :
    Nat.card {m : σ →₀ ℕ // Finsupp.weight (bidegreeWeight side) m = (a, b)} =
      Nat.multichoose (Fintype.card {i : σ // side i = true}) a *
      Nat.multichoose (Fintype.card {i : σ // side i = false}) b := by
  rw [Nat.card_congr (bidegreeFinsuppExponentsEquiv side a b), Nat.card_prod,
    card_degree_exponents, card_degree_exponents]

/-- 混合算子所用多项式子空间的确切有限维数。 -/
theorem bidegreeSubmodule_finrank (K : Type u) [Field K]
    {σ : Type v} [Fintype σ] (side : σ → Bool) (a b : ℕ) :
    Module.finrank K (bidegreeSubmodule (K := K) side a b) =
      Nat.multichoose (Fintype.card {i : σ // side i = true}) a *
      Nat.multichoose (Fintype.card {i : σ // side i = false}) b := by
  unfold bidegreeSubmodule
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank K (MvPolynomial.restrictSupport K
    {m : σ →₀ ℕ | Finsupp.weight (bidegreeWeight side) m = (a, b)}) = _
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  exact card_bidegree_finsupp_exponents side a b

/-- 隔板法表述，无须假设非空。 -/
theorem bidegreeSubmodule_finrank_choose (K : Type u) [Field K]
    {σ : Type v} [Fintype σ] (side : σ → Bool) (a b : ℕ) :
    Module.finrank K (bidegreeSubmodule (K := K) side a b) =
      Nat.choose (Fintype.card {i : σ // side i = true} + a - 1) a *
      Nat.choose (Fintype.card {i : σ // side i = false} + b - 1) b := by
  rw [bidegreeSubmodule_finrank, Nat.multichoose_eq, Nat.multichoose_eq]

end Problem335

end

end OAI

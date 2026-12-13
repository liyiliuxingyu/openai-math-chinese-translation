import OAI.Algebra.DepthFive.MixedOperator
import OAI.Algebra.DepthFive.OperatorRank
import OAI.Algebra.DepthFive.MixedOperatorBidegree
import OAI.Algebra.DepthFive.RankMeasure
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 混合算子经中间双次数空间的分解。
最初的陪域是整个多项式空间。将陪域限制到一个
双次数子模并不改变像的维数，下面将证明这一点。 -/

noncomputable section
open scoped BigOperators

namespace Problem335

variable {σ K : Type*} [Field K]

/-- 将完整算子的定义域限制到有限双次数空间，并将其视为
关于定义该算子的多项式的线性族。 -/
def sourceMixedOperator (isV : σ → Bool) (a b : ℕ) :
    MvPolynomial σ K →ₗ[K]
      (bidegreeSubmodule (K := K) isV a b →ₗ[K] MvPolynomial σ K) where
  toFun p := (mixedOperator isV p).comp (bidegreeSubmodule isV a b).subtype
  map_add' p q := by
    ext f
    simp
  map_smul' c p := by
    ext f
    simp

@[simp] theorem sourceMixedOperator_apply (isV : σ → Bool) (a b : ℕ)
    (p : MvPolynomial σ K) (f : bidegreeSubmodule (K := K) isV a b) :
    sourceMixedOperator isV a b p f = mixedOperator isV p (f : MvPolynomial σ K) := rfl

/-- 与 `p` 对应的算子将源空间映入所给的中间空间。 -/
def intermediateStart (isV : σ → Bool) (a b c d : ℕ)
    (p : MvPolynomial σ K)
    (h : ∀ f : bidegreeSubmodule (K := K) isV a b,
      mixedOperator isV p (f : MvPolynomial σ K) ∈ bidegreeSubmodule isV c d) :
    bidegreeSubmodule (K := K) isV a b →ₗ[K] bidegreeSubmodule (K := K) isV c d :=
  LinearMap.codRestrict _ (sourceMixedOperator isV a b p) h

/-- 分解给出具体线性映射之间的等式，因而比秩的
不等式更强。最右端的多项式因子最先作用。 -/
theorem sourceMixedOperator_mul_factorization (isV : σ → Bool) (a b c d : ℕ)
    (p q : MvPolynomial σ K)
    (h : ∀ f : bidegreeSubmodule (K := K) isV a b,
      mixedOperator isV p (f : MvPolynomial σ K) ∈ bidegreeSubmodule isV c d) :
    sourceMixedOperator isV a b (q * p) =
      (sourceMixedOperator isV c d q).comp
        (intermediateStart isV a b c d p h) := by
  apply LinearMap.ext
  intro f
  exact mixedOperator_mul_apply isV q p f

/-- 任何经中间双次数空间的分解都以该空间的维数
给出秩的上界。 -/
theorem sourceMixedOperator_mul_rank_le [Finite σ]
    (isV : σ → Bool) (a b c d : ℕ) (p q : MvPolynomial σ K)
    (h : ∀ f : bidegreeSubmodule (K := K) isV a b,
      mixedOperator isV p (f : MvPolynomial σ K) ∈ bidegreeSubmodule isV c d) :
    RankMeasure.mapRank (sourceMixedOperator isV a b (q * p)) ≤
      Module.finrank K (bidegreeSubmodule (K := K) isV c d) := by
  rw [sourceMixedOperator_mul_factorization isV a b c d p q h]
  exact RankMeasure.mapRank_factor_le _ _

/-- 选定的子乘积的双次数等于被选中各因子的双次数
之和，对未选中的因子不作任何要求。 -/
theorem selected_bidegree_product_mem {ι : Type*} (s : Finset ι)
    (selected : ι → Prop) [DecidablePred selected]
    (Q : ι → MvPolynomial σ K) (i j : ι → ℕ) (isV : σ → Bool)
    (hQ : ∀ l ∈ s, Q l ∈ bidegreeSubmodule isV (i l) (j l)) :
    (∏ l ∈ s.filter selected, Q l) ∈
      bidegreeSubmodule isV (∑ l ∈ s.filter selected, i l)
        (∑ l ∈ s.filter selected, j l) := by
  have hp := MvPolynomial.IsWeightedHomogeneous.prod (s.filter selected) Q
    (fun l => (i l, j l)) (w := bidegreeWeight isV)
    (fun l hl => hQ l (Finset.mem_filter.mp hl).1)
  rw [← prod_mk_sum] at hp
  exact hp

/-- 在可交换的多项式乘积中，任意选定的一组因子都可以
最先作用。乘积秩的证明中选取的是
双次数的比例偏差为正的因子。 -/
theorem sourceMixedOperator_prod_rank_le [Finite σ] {ι : Type*}
    (s : Finset ι) (selected : ι → Prop) [DecidablePred selected]
    (Q : ι → MvPolynomial σ K) (isV : σ → Bool) (a b c d : ℕ)
    (h : ∀ f : bidegreeSubmodule (K := K) isV a b,
      mixedOperator isV (∏ j ∈ s.filter selected, Q j) (f : MvPolynomial σ K) ∈
        bidegreeSubmodule isV c d) :
    RankMeasure.mapRank (sourceMixedOperator isV a b (∏ j ∈ s, Q j)) ≤
      Module.finrank K (bidegreeSubmodule (K := K) isV c d) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not s selected Q, mul_comm]
  exact sourceMixedOperator_mul_rank_le isV a b c d _ _ h

/-- 选定的齐次子乘积给出实际的中间空间维数
上界。只要求其总微分次数不超过源空间所允许的次数。 -/
theorem sourceMixedOperator_homogeneous_prod_rank_le [Finite σ] {ι : Type*}
    (s : Finset ι) (selected : ι → Prop) [DecidablePred selected]
    (Q : ι → MvPolynomial σ K) (i j : ι → ℕ) (isV : σ → Bool) (a b : ℕ)
    (hQ : ∀ l ∈ s, Q l ∈ bidegreeSubmodule isV (i l) (j l))
    (hi : (∑ l ∈ s.filter selected, i l) ≤ a) :
    RankMeasure.mapRank (sourceMixedOperator isV a b (∏ l ∈ s, Q l)) ≤
      Module.finrank K (bidegreeSubmodule (K := K) isV
        (a - ∑ l ∈ s.filter selected, i l)
        (b + ∑ l ∈ s.filter selected, j l)) := by
  apply sourceMixedOperator_prod_rank_le s selected Q isV a b
  intro f
  exact mixedOperator_mem_bidegreeSubmodule isV hi
    (selected_bidegree_product_mem s selected Q i j isV hQ) f.property

/-- 特化到一个双次数赋值所对应的分量乘积。
这就是乘积秩引理中在对
各赋值求和之前所用的几何秩估计。 -/
theorem sourceMixedOperator_component_prod_rank_le [Finite σ] {ι : Type*}
    (s : Finset ι) (selected : ι → Prop) [DecidablePred selected]
    (Q : ι → MvPolynomial σ K) (e i : ι → ℕ) (isV : σ → Bool) (a b : ℕ)
    (hi : (∑ l ∈ s.filter selected, i l) ≤ a) :
    RankMeasure.mapRank (sourceMixedOperator isV a b
      (∏ l ∈ s, bidegreeComponent isV (i l) (e l - i l) (Q l))) ≤
      Module.finrank K (bidegreeSubmodule (K := K) isV
        (a - ∑ l ∈ s.filter selected, i l)
        (b + ∑ l ∈ s.filter selected, (e l - i l))) := by
  exact sourceMixedOperator_homogeneous_prod_rank_le s selected
    (fun l => bidegreeComponent isV (i l) (e l - i l) (Q l))
    i (fun l => e l - i l) isV a b
    (fun l _ => bidegreeComponent_mem isV (i l) (e l - i l) (Q l)) hi

/-- 总微分次数的上界足以处理任意选取的一组因子。
这一版本便于处理各次数之和被限定为 `k` 的赋值。 -/
theorem sourceMixedOperator_component_prod_rank_le_of_sum_le [Finite σ]
    {ι : Type*} (s : Finset ι) (selected : ι → Prop) [DecidablePred selected]
    (Q : ι → MvPolynomial σ K) (e i : ι → ℕ) (isV : σ → Bool) (a b : ℕ)
    (hi : (∑ l ∈ s, i l) ≤ a) :
    RankMeasure.mapRank (sourceMixedOperator isV a b
      (∏ l ∈ s, bidegreeComponent isV (i l) (e l - i l) (Q l))) ≤
      Module.finrank K (bidegreeSubmodule (K := K) isV
        (a - ∑ l ∈ s.filter selected, i l)
        (b + ∑ l ∈ s.filter selected, (e l - i l))) := by
  apply sourceMixedOperator_component_prod_rank_le s selected Q e i isV a b
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)).trans hi

/-- 将陪域从固定双次数空间扩大到整个多项式空间
不会改变像的维数。 -/
theorem mapRank_subtype_comp {V : Type*} [AddCommGroup V] [Module K V]
    (Z : Submodule K (MvPolynomial σ K)) (f : V →ₗ[K] Z) :
    RankMeasure.mapRank (Z.subtype.comp f) = RankMeasure.mapRank f := by
  unfold RankMeasure.mapRank
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_subtype_eq Z f.range

/-- 因此，限制了陪域的混合算子与只限制了定义域的
混合算子的秩完全相同。 -/
theorem sourceMixedOperator_codRestrict_rank (isV : σ → Bool) (a b c d : ℕ)
    (p : MvPolynomial σ K)
    (h : ∀ f : bidegreeSubmodule (K := K) isV a b,
      mixedOperator isV p (f : MvPolynomial σ K) ∈ bidegreeSubmodule isV c d) :
    RankMeasure.mapRank (intermediateStart isV a b c d p h) =
      RankMeasure.mapRank (sourceMixedOperator isV a b p) := by
  have heq : (bidegreeSubmodule (K := K) isV c d).subtype.comp
      (intermediateStart isV a b c d p h) =
      sourceMixedOperator isV a b p := by
    apply LinearMap.ext
    intro f
    rfl
  rw [← heq]
  exact (mapRank_subtype_comp _ _).symm

end Problem335

end

end OAI

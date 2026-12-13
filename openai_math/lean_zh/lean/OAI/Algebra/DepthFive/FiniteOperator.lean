import OAI.Algebra.DepthFive.OperatorRank
import OAI.Algebra.DepthFive.MixedOperator
import OAI.Algebra.DepthFive.RankMeasure
import OAI.Algebra.DepthFive.MixedOperatorBidegree
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 有限维源空间上的秩度量及其乘积分解。 -/

noncomputable section
open scoped BigOperators

namespace Problem335

variable {σ K : Type*} [Field K]

/-- 将完整代换算子限制到双次数固定的源空间。
保留整个多项式空间作陪域，可避免不必要的次数转换。 -/
def rawOperatorFamily (isV : σ → Bool) (a b : ℕ) :
    MvPolynomial σ K →ₗ[K]
      (bidegreeSubmodule (K := K) isV a b →ₗ[K] MvPolynomial σ K) :=
  RankMeasure.restrictFamily (mixedOperator isV).toLinearMap
    (bidegreeSubmodule isV a b)

@[simp] theorem rawOperatorFamily_apply (isV : σ → Bool) (a b : ℕ)
    (q : MvPolynomial σ K) (p : bidegreeSubmodule (K := K) isV a b) :
    rawOperatorFamily isV a b q p = mixedOperator isV q p := rfl

/-- 先将定义多项式投影到双次数 `(k,m)` 的分量，再作代换。 -/
def bidegreeOperatorFamily (isV : σ → Bool) (a b k m : ℕ) :
    MvPolynomial σ K →ₗ[K]
      (bidegreeSubmodule (K := K) isV a b →ₗ[K] MvPolynomial σ K) :=
  (rawOperatorFamily isV a b).comp (bidegreeComponent isV k m)

@[simp] theorem bidegreeOperatorFamily_apply (isV : σ → Bool) (a b k m : ℕ)
    (q : MvPolynomial σ K) (p : bidegreeSubmodule (K := K) isV a b) :
    bidegreeOperatorFamily isV a b k m q p =
      mixedOperator isV (bidegreeComponent isV k m q) p := rfl

/-- 手稿中的秩度量，以环境空间为陪域。 -/
def bidegreeRank (isV : σ → Bool) (a b k m : ℕ) (q : MvPolynomial σ K) : ℕ :=
  RankMeasure.measure (bidegreeOperatorFamily isV a b k m) q

@[simp] theorem bidegreeRank_zero (isV : σ → Bool) (a b k m : ℕ) :
    bidegreeRank (K := K) isV a b k m 0 = 0 :=
  RankMeasure.measure_zero _

 theorem bidegreeRank_smul (isV : σ → Bool) (a b k m : ℕ)
    (q : MvPolynomial σ K) (c : K) (hc : c ≠ 0) :
    bidegreeRank isV a b k m (c • q) = bidegreeRank isV a b k m q :=
  RankMeasure.measure_smul _ c hc q

 theorem bidegreeRank_add_le [Finite σ] (isV : σ → Bool) (a b k m : ℕ)
    (q r : MvPolynomial σ K) :
    bidegreeRank isV a b k m (q + r) ≤
      bidegreeRank isV a b k m q + bidegreeRank isV a b k m r :=
  RankMeasure.measure_add_le _ q r

 theorem bidegreeRank_sum_le [Finite σ] {ι : Type*} (s : Finset ι)
    (isV : σ → Bool) (a b k m : ℕ) (q : ι → MvPolynomial σ K) :
    bidegreeRank isV a b k m (∑ i ∈ s, q i) ≤
      ∑ i ∈ s, bidegreeRank isV a b k m (q i) :=
  RankMeasure.measure_sum_le _ s q

 theorem bidegreeRank_eq_raw_of_mem (isV : σ → Bool) (a b k m : ℕ)
    {q : MvPolynomial σ K} (hq : q ∈ bidegreeSubmodule isV k m) :
    bidegreeRank isV a b k m q =
      RankMeasure.mapRank (rawOperatorFamily isV a b q) := by
  unfold bidegreeRank RankMeasure.measure bidegreeOperatorFamily
  rw [LinearMap.comp_apply, bidegreeComponent_eq_self hq]

/-- 投影后的乘积映射是各因子双次数固定时所得映射之和。 -/
theorem bidegreeOperatorFamily_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (isV : σ → Bool) (a b k m : ℕ) (e : ι → ℕ)
    (q : ι → MvPolynomial σ K) (hq : ∀ j, (q j).IsHomogeneous (e j)) :
    bidegreeOperatorFamily isV a b k m (∏ j, q j) =
      ∑ d : (∀ j : ι, Fin (e j + 1)),
        if (∑ j : ι, (d j : ℕ)) = k ∧ (∑ j : ι, (e j - (d j : ℕ))) = m then
          rawOperatorFamily isV a b
            (∏ j, bidegreeComponent isV (d j) (e j - d j) (q j))
        else 0 := by
  classical
  change rawOperatorFamily isV a b
      (bidegreeComponent isV k m (∏ j, q j)) = _
  rw [bidegreeComponent_product isV e q hq, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> simp

/-- 利用次可加性，将乘积的秩归约到满足约束的各个赋值。 -/
theorem bidegreeRank_product_le [Finite σ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (isV : σ → Bool) (a b k m : ℕ) (e : ι → ℕ)
    (q : ι → MvPolynomial σ K) (hq : ∀ j, (q j).IsHomogeneous (e j)) :
    bidegreeRank isV a b k m (∏ j, q j) ≤
      ∑ d : (∀ j : ι, Fin (e j + 1)),
        if (∑ j : ι, (d j : ℕ)) = k ∧ (∑ j : ι, (e j - (d j : ℕ))) = m then
          RankMeasure.mapRank (rawOperatorFamily isV a b
            (∏ j, bidegreeComponent isV (d j) (e j - d j) (q j)))
        else 0 := by
  classical
  unfold bidegreeRank RankMeasure.measure
  rw [bidegreeOperatorFamily_product isV a b k m e q hq]
  convert RankMeasure.mapRank_sum_le Finset.univ
    (fun d : (∀ j : ι, Fin (e j + 1)) =>
      if (∑ j : ι, (d j : ℕ)) = k ∧ (∑ j : ι, (e j - (d j : ℕ))) = m then
        rawOperatorFamily isV a b
          (∏ j, bidegreeComponent isV (d j) (e j - d j) (q j))
      else 0) using 1
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> simp

/-- 用任意包含像的子空间替换作为陪域的环境空间，
秩度量完全不变。 -/
theorem rawOperatorFamily_rank_codRestrict (isV : σ → Bool) (a b : ℕ)
    (q : MvPolynomial σ K) (T : Submodule K (MvPolynomial σ K))
    (hT : ∀ p : bidegreeSubmodule (K := K) isV a b,
      rawOperatorFamily isV a b q p ∈ T) :
    RankMeasure.mapRank ((rawOperatorFamily isV a b q).codRestrict T hT) =
      RankMeasure.mapRank (rawOperatorFamily isV a b q) := by
  have h := RankMeasure.mapRank_subtype_comp T
    ((rawOperatorFamily isV a b q).codRestrict T hT)
  exact h.symm

/-- 明确给出目标双次数的有限维算子。
当 `k > a` 时，该映射为零，因而无须论证次数不等式。 -/
def finiteMixedOperator (isV : σ → Bool) (a b k m : ℕ) :
    MvPolynomial σ K →ₗ[K]
      (bidegreeSubmodule (K := K) isV a b →ₗ[K]
        bidegreeSubmodule (K := K) isV (a - k) (b + m)) where
  toFun q := (bidegreeOperatorFamily isV a b k m q).codRestrict
    (bidegreeSubmodule isV (a - k) (b + m)) (fun p =>
      mixedOperator_mem_bidegreeSubmodule_all isV
        (bidegreeComponent_mem isV k m q) p.property)
  map_add' q r := by
    ext p : 2
    exact LinearMap.congr_fun (map_add (bidegreeOperatorFamily isV a b k m) q r) p
  map_smul' c q := by
    ext p : 2
    exact LinearMap.congr_fun (map_smul (bidegreeOperatorFamily isV a b k m) c q) p

@[simp] theorem finiteMixedOperator_apply_coe (isV : σ → Bool) (a b k m : ℕ)
    (q : MvPolynomial σ K) (p : bidegreeSubmodule (K := K) isV a b) :
    (finiteMixedOperator isV a b k m q p : MvPolynomial σ K) =
      mixedOperator isV (bidegreeComponent isV k m q) p := rfl

/-- 对双次数为 `(k,m)` 的多项式无须再作投影。 -/
theorem finiteMixedOperator_apply_of_mem (isV : σ → Bool) (a b k m : ℕ)
    {q : MvPolynomial σ K} (hq : q ∈ bidegreeSubmodule isV k m)
    (p : bidegreeSubmodule (K := K) isV a b) :
    (finiteMixedOperator isV a b k m q p : MvPolynomial σ K) =
      mixedOperator isV q p := by
  rw [finiteMixedOperator_apply_coe, bidegreeComponent_eq_self hq]

/-- 内在定义的有限维映射的秩与取环境空间为陪域时的秩相同。 -/
theorem finiteMixedOperator_rank (isV : σ → Bool) (a b k m : ℕ)
    (q : MvPolynomial σ K) :
    RankMeasure.mapRank (finiteMixedOperator isV a b k m q) =
      bidegreeRank isV a b k m q := by
  have h := RankMeasure.mapRank_subtype_comp
    (bidegreeSubmodule (K := K) isV (a - k) (b + m))
    (finiteMixedOperator isV a b k m q)
  exact h.symm

end Problem335

end

end OAI

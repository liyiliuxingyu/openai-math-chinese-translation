import OAI.Geometry.Hirsch.Potential
import Mathlib.Combinatorics.SimpleGraph.Diam
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-!
# 简单多胞体的超多项式图直径

每给定一个次多项式级的面维数上界，限制每步只能沿不超过该维数的面移动，定理 1.1 就给出一个多胞体族。
将移动限制在边上，就得到 `graph_diameter_beats_polynomials`，其中同一个族
适用于所有实系数多项式。定理 1.2 则预先指定维数和刻面数超出维数的差值。

本构造及其数值分层的界依照论文
*简单多胞体的超多项式图直径*给出。
-/

noncomputable section

open Filter

namespace OAI.Geometry.Hirsch

/-- 用于驱动时钟构造的数值分层。 -/
theorem Layer.numericalLayers : Layer.NumericalLayers :=
  Layer.numerical_of_primary Layer.primary

/-- 提供时钟请求和松弛量请求的调度器。 -/
theorem scheduler : SchedulerTheorem :=
  Layer.scheduler_of_layers (Layer.layers_of_numerical Layer.numericalLayers)

/-- 整体穿越与指定的局部穿越同时满足的下界。 -/
theorem finiteScale : FiniteScale := finiteScale_of_scheduler scheduler

/-- 经过封顶、扰动和有理化后的穿越构造。 -/
theorem capped : CapLemma := cap_of_crossing finiteScale

/-- 定理 1.1，显式给出使目标函数达到最大值和最小值的顶点。 -/
theorem main :
  ∀ moves : ℕ → ℕ, (∀ n, 0 < moves n) → Subpolynomial moves →
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple poly.body ∧ (graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
      Subpolynomial (fun n => (family n).poly.dimension) ∧
      Superpolynomial (fun n => (family n).poly.dist (moves n)
        (family n).obj.high (family n).obj.low) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
          (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last := main_of_cap capped

/-- 用 mathlib 中的无向图直径表述定理 1.1。目标函数和两个渐近界
均针对同一个族，该族在选取分离指数之前就已确定。 -/
theorem theorem_1_1 (moves : ℕ → ℕ) (positive : ∀ n, 0 < moves n) (sub : Subpolynomial moves) :
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple poly.body ∧ (graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
      Subpolynomial (fun n => (family n).poly.dimension) ∧
      Superpolynomial (fun n => (graph (family n).poly.body (moves n)).diam) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : (family n).poly.V, (n : ℝ)^(-alpha) ≤ (family n).obj.gap first last →
          (n : ℝ)^exponent ≤ (family n).poly.dist (moves n) first last := by
  obtain ⟨F,hF,hd,hh,hs⟩ := main moves positive sub
  refine ⟨F,hF,hd,fun exponent => ?_,hs⟩
  filter_upwards [hF,hh exponent] with n hn hl
  have conn := hn.2.1.mono (graph_mono (F n).poly.body (positive n))
  exact hl.trans (Nat.cast_le.mpr (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp conn)))

/-- 对每个充分大的刻面数，考虑通常的无向图沿边距离。 -/
theorem superpolynomial_graph_diameter :
    ∃ family : ℕ → Polytope,
      (∀ᶠ n in atTop, Simple (family n).body ∧ (graph (family n).body 1).Connected ∧
        (family n).facetCount = n) ∧
      Subpolynomial (fun n => (family n).dimension) ∧
      Superpolynomial (fun n => (graph (family n).body 1).diam) := by
  have sub : Subpolynomial (fun _ => 1) := by
    intro eps he
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using Real.one_le_rpow (show (1 : ℝ) ≤ n by exact_mod_cast hn) he.le
  obtain ⟨F,hF,hd,hh,_⟩ := theorem_1_1 _ (fun _ => Nat.zero_lt_one) sub
  exact ⟨fun n => (F n).poly,hF,hd,hh⟩

/-- 对每个实系数多项式，同一个族的图直径最终都超过该多项式。 -/
theorem graph_diameter_beats_polynomials :
    ∃ family : ℕ → Polytope,
      (∀ᶠ n in atTop, Simple (family n).body ∧ (graph (family n).body 1).Connected ∧
        (family n).facetCount = n) ∧
      Subpolynomial (fun n => (family n).dimension) ∧
      ∀ p : Polynomial ℝ, ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) < (graph (family n).body 1).diam := by
  obtain ⟨F,hF,hd,hg⟩ := superpolynomial_graph_diameter
  refine ⟨F,hF,hd,fun p => ?_⟩
  let C := ∑ i ∈ Finset.range (p.natDegree+1), |p.coeff i|
  obtain ⟨m,hm⟩ := exists_nat_gt C
  filter_upwards [hg (p.natDegree+1 : ℕ),eventually_gt_atTop m] with n hn hlarge
  have hpos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hC : C < (n : ℝ) := hm.trans (Nat.cast_lt.mpr hlarge)
  rw [Real.rpow_natCast,pow_succ'] at hn
  calc
    p.eval (n : ℝ) ≤ C * (n : ℝ)^p.natDegree := by
      rw [Polynomial.eval_eq_sum_range]; unfold C; rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (by positivity) (abs_nonneg _)
    _ < (n : ℝ) * (n : ℝ)^p.natDegree := mul_lt_mul_of_pos_right hC (by positivity)
    _ ≤ _ := hn

/-- 即使只考虑图连通的有界简单有理多胞体，也不存在一个关于刻面数的
多项式，能同时控制所有顶点对之间的沿边距离。 -/
theorem not_polynomialHirsch :
  ¬ (∃ coeff power : ℕ, ∀ poly : Polytope, Simple poly.body → (graph poly.body 1).Connected →
    ∀ first last : poly.V, poly.dist 1 first last ≤ coeff * (poly.facetCount + 1) ^ power) := not_polynomialHirsch_of_main main

/-- 定理 1.2，预先指定维数和刻面数超出维数的差值。 -/
theorem theorem_1_2 :
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ c delta : ℝ, 0 < c ∧ 0 < delta ∧
    ∃ threshold : ℕ, ∀ d excess : ℕ, threshold ≤ min d excess →
      ∃ poly : Polytope, Simple poly.body ∧ (graph poly.body 1).Connected ∧
        poly.dimension = d ∧ poly.facetCount = d + excess ∧
        ∃ first last : poly.V,
          c * excess * min ((excess : ℝ) ^ a) ((d : ℝ) ^ b) ≤
            poly.dist ⌊((min d excess : ℕ) : ℝ) ^ delta⌋₊ first last := excess_of_cap capped

end OAI.Geometry.Hirsch

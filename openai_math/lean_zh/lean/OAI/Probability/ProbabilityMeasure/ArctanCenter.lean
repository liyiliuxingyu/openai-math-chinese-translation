import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 概率分布的反正切中心

实数上的每个概率分布都有唯一的反正切中心，无需任何矩条件。
该中心仅依赖于分布，具有平移等变性，并且关于弱收敛连续。
平移后的对数直径分布的收敛性可推出标量归一化的极限。
这里未断言 FK 模型或生成树的 GHP 收敛定理成立。
-/

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

noncomputable section
namespace MetricMeasureLimits.DiameterCenter

/-- 以给定的确定性实数为中心进行中心化后，取反正切所得的期望。 -/
def score (μ : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  ∫ y, Real.arctan (y - t) ∂(μ : Measure ℝ)

private lemma norm_arctan_le (x : ℝ) : ‖Real.arctan x‖ ≤ Real.pi / 2 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.arctan_mem_Ioo x).1.le, (Real.arctan_mem_Ioo x).2.le⟩

lemma integrable_score (μ : ProbabilityMeasure ℝ) (t : ℝ) :
    Integrable (fun y => Real.arctan (y - t)) (μ : Measure ℝ) := by
  apply (integrable_const (Real.pi / 2)).mono'
  · exact (Real.continuous_arctan.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · exact ae_of_all _ fun y => norm_arctan_le (y - t)

lemma continuous_score (μ : ProbabilityMeasure ℝ) : Continuous (score μ) := by
  refine continuous_of_dominated (bound := fun _ => Real.pi / 2) ?_ ?_
    (integrable_const _) ?_
  · intro t
    exact (Real.continuous_arctan.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun y => norm_arctan_le (y - t)
  · exact ae_of_all _ fun y =>
      Real.continuous_arctan.comp (continuous_const.sub continuous_id)

lemma strictAnti_score (μ : ProbabilityMeasure ℝ) : StrictAnti (score μ) := by
  intro s t hst
  have hpos (y : ℝ) : 0 < Real.arctan (y - s) - Real.arctan (y - t) := by
    exact sub_pos.mpr (Real.arctan_strictMono (sub_lt_sub_left hst y))
  have hint : Integrable (fun y => Real.arctan (y - s) - Real.arctan (y - t))
      (μ : Measure ℝ) := (integrable_score μ s).sub (integrable_score μ t)
  have hsupp : Function.support (fun y => Real.arctan (y - s) - Real.arctan (y - t))
      = Set.univ := by
    ext y
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (hpos y).ne'
  have hi : 0 < ∫ y, Real.arctan (y - s) - Real.arctan (y - t) ∂(μ : Measure ℝ) := by
    rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hint, hsupp]
    simp
  rw [integral_sub (integrable_score μ s) (integrable_score μ t)] at hi
  exact sub_pos.mp hi

lemma tendsto_score_atTop (μ : ProbabilityMeasure ℝ) :
    Tendsto (score μ) atTop (𝓝 (-(Real.pi / 2))) := by
  have h : Tendsto (score μ) atTop
      (𝓝 (∫ _ : ℝ, -(Real.pi / 2) ∂(μ : Measure ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.pi / 2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun t => (integrable_score μ t).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun y => norm_arctan_le (y - t)
    · refine ae_of_all _ fun y => ?_
      apply Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds |>.comp
      change Tendsto (fun t : ℝ => y - t) _ _
      simpa only [sub_eq_add_neg] using
        tendsto_atBot_add_const_left atTop y tendsto_neg_atTop_atBot
  simpa using h

lemma tendsto_score_atBot (μ : ProbabilityMeasure ℝ) :
    Tendsto (score μ) atBot (𝓝 (Real.pi / 2)) := by
  have h : Tendsto (score μ) atBot
      (𝓝 (∫ _ : ℝ, Real.pi / 2 ∂(μ : Measure ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.pi / 2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun t => (integrable_score μ t).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun y => norm_arctan_le (y - t)
    · refine ae_of_all _ fun y => ?_
      apply Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      change Tendsto (fun t : ℝ => y - t) _ _
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_left atBot y tendsto_neg_atBot_atTop
  simpa using h

/-- 实数上的每个概率分布都有唯一的反正切中心，无需任何矩条件。
这是 `measure:center` 中关于存在性与唯一性的部分。 -/
theorem existsUnique_center (μ : ProbabilityMeasure ℝ) :
    ∃! t : ℝ, score μ t = 0 := by
  have hneg : ∃ t, score μ t < 0 :=
    ((tendsto_score_atTop μ).eventually_lt_const (by have := Real.pi_pos; linarith)).exists
  have hpos : ∃ t, 0 < score μ t :=
    ((tendsto_score_atBot μ).eventually_const_lt (by have := Real.pi_pos; linarith)).exists
  obtain ⟨m, hm⟩ := mem_range_of_exists_le_of_exists_ge (continuous_score μ)
    (hneg.imp fun _ h => h.le) (hpos.imp fun _ h => h.le)
  refine ⟨m, hm, ?_⟩
  intro t ht
  exact (strictAnti_score μ).injective (ht.trans hm.symm)

/-- 该中心仅由无条件概率分布决定。 -/
def center (μ : ProbabilityMeasure ℝ) : ℝ := (existsUnique_center μ).choose

@[simp] theorem score_center (μ : ProbabilityMeasure ℝ) : score μ (center μ) = 0 :=
  (existsUnique_center μ).choose_spec.1

lemma center_eq_of_score_eq_zero (μ : ProbabilityMeasure ℝ) {t : ℝ}
    (ht : score μ t = 0) : center μ = t :=
  (strictAnti_score μ).injective ((score_center μ).trans ht.symm)

lemma score_pos_iff (μ : ProbabilityMeasure ℝ) (t : ℝ) :
    0 < score μ t ↔ t < center μ := by
  rw [← score_center μ, (strictAnti_score μ).lt_iff_gt]

lemma score_neg_iff (μ : ProbabilityMeasure ℝ) (t : ℝ) :
    score μ t < 0 ↔ center μ < t := by
  rw [← score_center μ, (strictAnti_score μ).lt_iff_gt]

/-- 沿平移量为 `c` 的映射对概率分布作推前。 -/
def translate (μ : ProbabilityMeasure ℝ) (c : ℝ) : ProbabilityMeasure ℝ :=
  μ.map (fun y => y + c)

lemma score_translate (μ : ProbabilityMeasure ℝ) (c t : ℝ) :
    score (translate μ c) (t + c) = score μ t := by
  unfold score translate
  rw [ProbabilityMeasure.toMeasure_map, integral_map_of_stronglyMeasurable
    (measurable_id'.add_const c)]
  · congr 1
    ext y
    congr 1
    ring
  · exact (Real.continuous_arctan.comp
      (continuous_id.sub continuous_const)).stronglyMeasurable

/-- `measure:center` 中的平移等变性。 -/
theorem center_translate (μ : ProbabilityMeasure ℝ) (c : ℝ) :
    center (translate μ c) = center μ + c := by
  apply center_eq_of_score_eq_zero
  rw [score_translate, score_center]

/-- 用于检验概率分布的有界连续反正切函数。 -/
def arctanTest (t : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => Real.arctan (y - t),
      Real.continuous_arctan.comp (continuous_id.sub continuous_const)⟩ Real.pi
    (fun x y => by
      calc
        dist (Real.arctan (x - t)) (Real.arctan (y - t))
            ≤ ‖Real.arctan (x - t)‖ + ‖Real.arctan (y - t)‖ := dist_le_norm_add_norm _ _
        _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add (norm_arctan_le _) (norm_arctan_le _)
        _ = Real.pi := by ring)

lemma continuous_score_law (t : ℝ) : Continuous (fun μ : ProbabilityMeasure ℝ => score μ t) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (arctanTest t)

/-- `measure:center` 中关于实数上概率分布弱收敛的连续性。
此处允许任意滤子，并不限于子序列上的滤子。 -/
theorem tendsto_center {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i => center (μs i)) l (𝓝 (center μ)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have ht := ((continuous_score_law a).tendsto μ).comp h
    have he := ht.eventually_const_lt ((score_pos_iff μ a).mpr ha)
    filter_upwards [he] with i hi
    exact (score_pos_iff (μs i) a).mp hi
  · intro b hb
    have ht := ((continuous_score_law b).tendsto μ).comp h
    have he := ht.eventually_lt_const ((score_neg_iff μ b).mpr hb)
    filter_upwards [he] with i hi
    exact (score_neg_iff (μs i) b).mp hi

/-- 无需任何矩条件即可定义的反正切中心，关于概率测度空间上
通常的弱拓扑连续。 -/
theorem continuous_center : Continuous center := by
  rw [continuous_iff_continuousAt]
  intro μ
  exact tendsto_center tendsto_id

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 将分布上的评分改写为概率空间上的期望。
只要求随机变量可测，无须假设其可积。 -/
lemma score_map (P : ProbabilityMeasure Ω) (Y : Ω → ℝ)
    (hY : AEMeasurable Y (P : Measure Ω)) (t : ℝ) :
    score (P.map Y) t = ∫ ω, Real.arctan (Y ω - t) ∂(P : Measure Ω) := by
  unfold score
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map hY (Real.continuous_arctan.comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable

/-- 对任意取有限实值的随机变量，给出 `measure:center` 中的
存在性与唯一性断言。定义中的期望是相对于
该变量的无条件概率分布取的。 -/
theorem existsUnique_randomVariable_center (P : ProbabilityMeasure Ω) (Y : Ω → ℝ)
    (hY : AEMeasurable Y (P : Measure Ω)) :
    ∃! m : ℝ, (∫ ω, Real.arctan (Y ω - m) ∂(P : Measure Ω)) = 0 := by
  simpa only [score_map P Y hY] using existsUnique_center (P.map Y)

/-- 分布相同则中心相同，因此更换概率空间
不会引起歧义。 -/
theorem center_eq_of_law_eq {Ω' : Type*} [MeasurableSpace Ω']
    (P : ProbabilityMeasure Ω) (Y : Ω → ℝ) (_hY : AEMeasurable Y (P : Measure Ω))
    (P' : ProbabilityMeasure Ω') (Y' : Ω' → ℝ) (_hY' : AEMeasurable Y' (P' : Measure Ω'))
    (h : P.map Y = P'.map Y') : center (P.map Y) = center (P'.map Y') :=
  congrArg center h

end RandomVariables

/-!
以下引理只证明 `measure:normalization` 中的标量部分。
这里，`ν` 是（截断）直径的对数的分布，`τ` 是极限直径对数
的分布。这里并未断言 FK 模型或树模型中的地图
满足所需的依分布收敛条件。
-/

/-- 归一化引理中的确定性尺度 `exp(m(ν) - m(τ))`。 -/
def diameterScale (ν τ : ProbabilityMeasure ℝ) : ℝ :=
  Real.exp (center ν - center τ)

lemma diameterScale_pos (ν τ : ProbabilityMeasure ℝ) : 0 < diameterScale ν τ :=
  Real.exp_pos _

/-- 即使各阶矩都不存在，所给的距离缩放因子也为正。 -/
lemma inv_diameterScale_pos (ν τ : ProbabilityMeasure ℝ) : 0 < (diameterScale ν τ)⁻¹ :=
  inv_pos.mpr (diameterScale_pos ν τ)

/-- 只要已证明中心化对数直径的分布收敛，
相应的确定性尺度之比就收敛到确定性乘子。
这就完成了 `measure:normalization` 中的标量步骤，
尚未给出 `thm:main` 所需的子序列上的几何与概率结果。 -/
theorem tendsto_diameterScale_ratio {ι : Type*} {l : Filter ι}
    (ν : ι → ProbabilityMeasure ℝ) (τ : ProbabilityMeasure ℝ)
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun i => translate (ν i) (-Real.log (s i))) l
      (𝓝 (translate τ (Real.log c)))) :
    Tendsto (fun i => diameterScale (ν i) τ / s i) l (𝓝 c) := by
  have hm := (tendsto_center h).sub_const (center τ)
  simp only [center_translate] at hm
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hm
  have hterm (i : ι) :
      Real.exp (center (ν i) + -Real.log (s i) - center τ) = diameterScale (ν i) τ / s i := by
    rw [show center (ν i) + -Real.log (s i) - center τ =
      (center (ν i) - center τ) - Real.log (s i) by ring]
    rw [Real.exp_sub, Real.exp_log (hs i)]
    rfl
  simpa only [Function.comp_def, hterm, add_sub_cancel_left, Real.exp_log hc] using hexp

/-- 沿这样的子序列，若参考尺度趋于无穷大，
则尺度的倒数趋于零。该结论仅涉及实数，
既未假设也未断言 GHP 收敛。 -/
theorem tendsto_inv_diameterScale_zero {ι : Type*} {l : Filter ι}
    (ν : ι → ProbabilityMeasure ℝ) (τ : ProbabilityMeasure ℝ)
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun i => translate (ν i) (-Real.log (s i))) l
      (𝓝 (translate τ (Real.log c)))) (hsInf : Tendsto s l atTop) :
    Tendsto (fun i => (diameterScale (ν i) τ)⁻¹) l (𝓝 (0 : ℝ)) := by
  have hr := (tendsto_diameterScale_ratio ν τ s hs c hc h).inv₀ hc.ne'
  have hz := tendsto_inv_atTop_zero.comp hsInf
  have hp := hr.mul hz
  have heq (i : ι) : (diameterScale (ν i) τ / s i)⁻¹ * (s i)⁻¹ =
      (diameterScale (ν i) τ)⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
    field_simp [(hs i).ne', (diameterScale_pos (ν i) τ).ne']
  simpa only [Function.comp_def, heq, mul_zero] using hp

end MetricMeasureLimits.DiameterCenter

end

end OAI

import OAI.Analysis.TraceCone.FiniteIdeal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 通过扩展迹锥传递理想

由加法幂等元可以恢复闭理想。令标量分别趋于零和无穷大，
可从相应极限恢复下半连续扩展迹的有限值理想与零值理想。
这些构造给出了第 2 节中的理想传递，参见
*迹锥对 Razak–Jacelon 稳定化的分类*（OpenAI，2026）。
-/

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

@[ext] theorem ext {τ σ : ExtendedTrace A} (h : ∀ a, τ a = σ a) : τ = σ := by
  cases τ
  cases σ
  congr
  exact funext h

/-- 扩展权的逐点加法，其中包括无穷值的运算。 -/
def add (τ σ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := τ a + σ a
  map_zero := by rw [τ.map_zero, σ.map_zero, add_zero]
  map_add a b := by rw [τ.map_add, σ.map_add]; ac_rfl
  map_scale r hr a := by rw [τ.map_scale r hr, σ.map_scale r hr, mul_add]
  tracial x := by rw [τ.tracial x, σ.tracial x]
  lowerSemicontinuous := τ.lowerSemicontinuous.add σ.lowerSemicontinuous

@[simp] theorem add_apply (τ σ : ExtendedTrace A) (a : Positive A) :
    τ.add σ a = τ a + σ a := rfl

/-- 零权，须与零理想对应的权区分。 -/
def zero : ExtendedTrace A where
  toFun _ := 0
  map_zero := rfl
  map_add _ _ := (add_zero _).symm
  map_scale _ _ _ := (mul_zero _).symm
  tracial _ := rfl
  lowerSemicontinuous := lowerSemicontinuous_const

@[simp] theorem zero_apply (a : Positive A) : (zero : ExtendedTrace A) a = 0 := rfl

/-- 加法幂等元不可能取有限非零值。 -/
theorem idempotent_values {τ : ExtendedTrace A} (hτ : τ.add τ = τ) (a : Positive A) :
    τ a = 0 ∨ τ a = ∞ := by
  by_cases ha : τ a = ∞
  · exact Or.inr ha
  · left
    apply (ENNReal.add_right_inj ha).mp
    simpa only [add_apply, add_zero] using congrArg (fun σ : ExtendedTrace A => σ a) hτ

end ExtendedTrace

/-- 系数代数中的一个具体的闭双边 ∗-理想。 -/
def ClosedIdeal (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :=
  {I : NonUnitalStarSubalgebra ℂ A // IsClosed (I : Set A) ∧
    (∀ (x y : A), y ∈ I → x * y ∈ I) ∧ (∀ (x y : A), x ∈ I → x * y ∈ I)}

namespace ClosedIdeal

instance : PartialOrder (ClosedIdeal A) := inferInstanceAs (PartialOrder (Subtype _))

/-- 在理想上取零、在理想外取无穷大的扩展迹。 -/
def weight (I : ClosedIdeal A) : ExtendedTrace A :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose

lemma weight_apply (I : ClosedIdeal A) (a : Positive A) :
    I.weight a = if a.1 ∈ I.1 then 0 else ∞ :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose_spec a

@[simp] theorem weight_idempotent (I : ClosedIdeal A) : I.weight.add I.weight = I.weight := by
  apply ExtendedTrace.ext
  intro a
  rw [ExtendedTrace.add_apply, weight_apply]
  split <;> simp

@[simp] theorem finiteIdeal_weight (I : ClosedIdeal A) : I.weight.finiteIdeal = I.1 := by
  apply le_antisymm
  · apply (ExtendedTrace.finiteIdeal_le_iff _ I.1 I.2.1 I.2.2.1 I.2.2.2).mpr
    intro a ha
    by_contra hn
    rw [weight_apply, ite_eq_right hn] at ha
    exact lt_irrefl _ ha
  · intro x hx
    apply NonUnitalStarSubalgebra.le_topologicalClosure I.weight.finiteSquareAlgebra
    change I.weight (Positive.starMul x) < ∞
    simp only [weight_apply, Positive.starMul, ite_eq_left (I.2.2.1 (star x) x hx)]
    exact ENNReal.zero_lt_top

lemma weight_injective : Function.Injective (weight : ClosedIdeal A → ExtendedTrace A) := by
  intro I J h
  apply Subtype.ext
  simpa only [finiteIdeal_weight] using congrArg ExtendedTrace.finiteIdeal h

/-- 仅用加法即可刻画理想所对应的权之间的反向序关系。 -/
theorem le_iff_add_weight (I J : ClosedIdeal A) :
    I ≤ J ↔ I.weight.add J.weight = I.weight := by
  constructor
  · intro h
    apply ExtendedTrace.ext
    intro a
    rw [ExtendedTrace.add_apply, weight_apply, weight_apply]
    by_cases ha : a.1 ∈ I.1
    · simp only [ite_eq_left ha, ite_eq_left (h ha), add_zero]
    · simp only [ite_eq_right ha, top_add]
  · intro h x hx
    have hs : star x * x ∈ I.1 := I.2.2.1 _ _ hx
    have hv := congrArg (fun τ : ExtendedTrace A => τ (Positive.starMul x)) h
    simp only [ExtendedTrace.add_apply, weight_apply, Positive.starMul, ite_eq_left hs,
      zero_add] at hv
    have hj : star x * x ∈ J.1 := by
      by_contra hn
      rw [ite_eq_right hn] at hv
      exact ENNReal.top_ne_zero hv
    exact (closed_ideal_star_mul_mem_iff J.1 J.2.1 J.2.2.1 x).mp hj

end ClosedIdeal

namespace ExtendedTrace

/-- 闭的有限值理想，其吸收性和闭性已得到证明。 -/
def finIdeal (τ : ExtendedTrace A) : ClosedIdeal A :=
  ⟨τ.finiteIdeal, τ.isClosed_finiteIdeal, fun x _ hy => τ.mul_mem_finiteIdeal_left x hy,
    fun _ y hx => τ.mul_mem_finiteIdeal_right hx y⟩

/-- 对于加法幂等元，其有限值理想中的每个正元的取值均为零。
这里下半连续性至关重要，因为有限值理想是取范数闭包得到的。 -/
theorem idempotent_zero_on_finIdeal {τ : ExtendedTrace A} (hτ : τ.add τ = τ)
    (a : Positive A) (ha : a.1 ∈ τ.finiteIdeal) : τ a = 0 := by
  obtain ⟨b, hb, ht⟩ := τ.finite_positive_dense a ha
  apply le_antisymm _ bot_le
  apply (τ.lowerSemicontinuous.isClosed_preimage 0).mem_of_tendsto ht
  apply Eventually.of_forall
  intro n
  have hzero : τ (b n) = 0 := (idempotent_values hτ (b n)).resolve_right (hb n).ne
  exact hzero.le

/-- 每个加法幂等元都恰为一个闭双边理想所对应的权。 -/
theorem idempotent_eq_weight {τ : ExtendedTrace A} (hτ : τ.add τ = τ) :
    τ.finIdeal.weight = τ := by
  apply ext
  intro a
  rw [ClosedIdeal.weight_apply]
  change (if a.1 ∈ τ.finiteIdeal then 0 else ∞) = τ a
  by_cases ha : a.1 ∈ τ.finiteIdeal
  · rw [ite_eq_left ha, idempotent_zero_on_finIdeal hτ a ha]
  · rw [ite_eq_right ha]
    exact (eq_top_iff.mpr (not_lt.mp (fun hf => ha
      (τ.positive_mem_finiteIdeal_of_finite a hf)))).symm

end ExtendedTrace

/-- 此处取全体加法幂等元，不另行选取迹的子类。 -/
def IdempotentTrace (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] := {τ : ExtendedTrace A // τ.add τ = τ}

/-- `st:ideals` 的证明第一段中给出的双射。 -/
def closedIdealEquivIdempotent : ClosedIdeal A ≃ IdempotentTrace A where
  toFun I := ⟨I.weight, I.weight_idempotent⟩
  invFun τ := τ.1.finIdeal
  left_inv I := Subtype.ext (ClosedIdeal.finiteIdeal_weight I)
  right_inv τ := Subtype.ext (ExtendedTrace.idempotent_eq_weight τ.2)

/-- 由截断的上极限与下极限条件定义的典范收敛的极限唯一性。 -/
theorem canonicalConvergence_unique {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → ExtendedTrace A) {τ σ : ExtendedTrace A}
    (hτ : CanonicalConvergence A l f τ) (hσ : CanonicalConvergence A l f σ) : τ = σ := by
  have hle {ρ κ : ExtendedTrace A} (hρ : CanonicalConvergence A l f ρ)
      (hκ : CanonicalConvergence A l f κ) (a : Positive A) : ρ a ≤ κ a := by
    rw [trace_eq_iSup_positive_cuts A ρ a]
    apply iSup_le
    intro ε
    apply iSup_le
    intro hε
    exact ((hρ (Positive.cut a ε) 1 (by norm_num)).2.trans liminf_le_limsup).trans
      (hκ a ε hε).1
  exact ExtendedTrace.ext fun a => le_antisymm (hle hτ hσ a) (hle hσ hτ a)


variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- 扩展迹锥之间的加性双射使两者的加法幂等元一一对应。 -/
def idempotentTraceEquiv (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : IdempotentTrace A ≃ IdempotentTrace B where
  toFun τ := ⟨e τ.1, by rw [← he, τ.2]⟩
  invFun σ := ⟨e.symm σ.1, by
    apply e.injective
    rw [he, e.apply_symm_apply, σ.2]⟩
  left_inv τ := Subtype.ext (e.symm_apply_apply τ.1)
  right_inv σ := Subtype.ext (e.apply_symm_apply σ.1)

/-- 由闭理想所对应的幂等迹权恢复这些闭理想。 -/
def closedIdealEquivOfAdditive (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : ClosedIdeal A ≃ ClosedIdeal B :=
  closedIdealEquivIdempotent.trans ((idempotentTraceEquiv e he).trans
    closedIdealEquivIdempotent.symm)

lemma closedIdealEquivOfAdditive_weight (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) (I : ClosedIdeal A) :
    (closedIdealEquivOfAdditive e he I).weight = e I.weight := by
  exact ExtendedTrace.idempotent_eq_weight
    ((idempotentTraceEquiv e he) (closedIdealEquivIdempotent I)).2

/-- 迹锥之间的加性双射诱导的闭理想之间的序同构。 -/
def closedIdealOrderEquivOfAdditive (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : ClosedIdeal A ≃o ClosedIdeal B where
  toEquiv := closedIdealEquivOfAdditive e he
  map_rel_iff' := by
    intro I J
    rw [ClosedIdeal.le_iff_add_weight, ClosedIdeal.le_iff_add_weight,
      closedIdealEquivOfAdditive_weight, closedIdealEquivOfAdditive_weight, ← he]
    exact e.injective.eq_iff


/-- 逐点收敛蕴含所指定的收敛性，但这里没有将其用作
该收敛性的定义（逆命题一般不成立）。 -/
theorem canonicalConvergence_of_pointwise {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → ExtendedTrace A) (σ : ExtendedTrace A)
    (h : ∀ a, Tendsto (fun i => f i a) l (𝓝 (σ a))) :
    CanonicalConvergence A l f σ := by
  intro a ε hε
  exact ⟨(h (Positive.cut a ε)).limsup_eq.le.trans (σ.monotone (Positive.cut_le a ε)),
    (h a).liminf_eq.symm.le⟩

/-- 用网的像滤子重新选取指标，不改变截断不等式。 -/
lemma canonicalConvergence_map_iff {ι κ : Type*} (l : Filter ι) (g : ι → κ)
    (f : κ → ExtendedTrace A) (σ : ExtendedTrace A) :
    CanonicalConvergence A (map g l) f σ ↔ CanonicalConvergence A l (f ∘ g) σ := by
  simp only [CanonicalConvergence, ← limsup_comp, ← liminf_comp, Function.comp_def]

/-- 保持迹锥上滤子的典范收敛性。
借助像滤子恒等式，可将该性质推广到指标类型任意的网。 -/
def PreservesCanonicalConvergence (f : ExtendedTrace A → ExtendedTrace B) : Prop :=
  ∀ (l : Filter (ExtendedTrace A)) (σ : ExtendedTrace A),
    CanonicalConvergence A l id σ → CanonicalConvergence B l f (f σ)

lemma PreservesCanonicalConvergence.net {f : ExtendedTrace A → ExtendedTrace B}
    (hf : PreservesCanonicalConvergence f) {ι : Type*} (l : Filter ι)
    (g : ι → ExtendedTrace A) (σ : ExtendedTrace A)
    (h : CanonicalConvergence A l g σ) :
    CanonicalConvergence B l (f ∘ g) (f σ) := by
  apply (canonicalConvergence_map_iff l g f (f σ)).mp
  apply hf
  apply (canonicalConvergence_map_iff l g id σ).mpr
  exact h

namespace ExtendedTrace

/-- 当正标量趋于零时，迹的相应标量倍收敛到有限值理想所对应的权。 -/
theorem scale_zero_limit (τ : ExtendedTrace A) :
    CanonicalConvergence A (𝓝[>] (0 : ℝ≥0)) (fun r => τ.scale r) τ.finIdeal.weight := by
  obtain ⟨I, hI, hl, hr, hu, _, ω, hω, hc⟩ := finite_domain_ideal_and_scalar_limit τ
  have he : I = τ.finiteIdeal := by
    apply le_antisymm
    · apply (hu τ.finiteIdeal τ.isClosed_finiteIdeal
        (fun x _ hy => τ.mul_mem_finiteIdeal_left x hy)
        (fun _ y hx => τ.mul_mem_finiteIdeal_right hx y)).mpr
      exact τ.positive_mem_finiteIdeal_of_finite
    · apply (τ.finiteIdeal_le_iff I hI hl hr).mpr
      exact (hu I hI hl hr).mp le_rfl
  have hωeq : ω = τ.finIdeal.weight := by
    apply ext
    intro a
    rw [hω, ClosedIdeal.weight_apply, he]
    rfl
  rwa [hωeq] at hc

lemma lowerSemicontinuous_supportWeight (τ : ExtendedTrace A) :
    LowerSemicontinuous (fun a : Positive A => if τ a = 0 then (0 : ℝ≥0∞) else ∞) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c = ∞
  · subst c
    simp
  · have he : (fun a : Positive A => if τ a = 0 then (0 : ℝ≥0∞) else ∞) ⁻¹' Set.Iic c =
        τ ⁻¹' Set.Iic 0 := by
      ext a
      by_cases ha : τ a = 0 <;> simp [ha, hc]
    rw [he]
    exact τ.lowerSemicontinuous.isClosed_preimage 0

/-- 逐点定义的迹的支撑权。下文将证明，它恰为该迹的零值理想
所对应的权，无须任意指定一个理想作为标签。 -/
def supportWeight (τ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := if τ a = 0 then 0 else ∞
  map_zero := by simp [τ.map_zero]
  map_add a b := by
    rw [τ.map_add]
    by_cases ha : τ a = 0 <;> by_cases hb : τ b = 0 <;> simp [ha, hb]
  map_scale r hr a := by
    rw [τ.map_scale r hr]
    by_cases ha : τ a = 0 <;> simp [ha, ENNReal.coe_ne_zero.mpr hr.ne']
  tracial x := by rw [τ.tracial x]
  lowerSemicontinuous := τ.lowerSemicontinuous_supportWeight

lemma supportWeight_apply (τ : ExtendedTrace A) (a : Positive A) :
    τ.supportWeight a = if τ a = 0 then 0 else ∞ := rfl

lemma supportWeight_idempotent (τ : ExtendedTrace A) :
    τ.supportWeight.add τ.supportWeight = τ.supportWeight := by
  apply ext
  intro a
  rw [add_apply, supportWeight_apply]
  split <;> simp

/-- 迹的零值理想是该代数中的一个具体的闭双边理想。
其中的正元由下文的 `mem_zeroIdeal_iff` 刻画。 -/
def zeroIdeal (τ : ExtendedTrace A) : ClosedIdeal A := τ.supportWeight.finIdeal

lemma mem_zeroIdeal_iff (τ : ExtendedTrace A) (a : Positive A) :
    a.1 ∈ τ.zeroIdeal.1 ↔ τ a = 0 := by
  constructor
  · intro ha
    have hh := idempotent_zero_on_finIdeal τ.supportWeight_idempotent a ha
    rw [supportWeight_apply] at hh
    by_contra hn
    rw [ite_eq_right hn] at hh
    exact ENNReal.top_ne_zero hh
  · intro ha
    apply τ.supportWeight.positive_mem_finiteIdeal_of_finite
    rw [supportWeight_apply, ite_eq_left ha]
    exact ENNReal.zero_lt_top

lemma zeroIdeal_weight (τ : ExtendedTrace A) : τ.zeroIdeal.weight = τ.supportWeight :=
  idempotent_eq_weight τ.supportWeight_idempotent

/-- `st:scalar-limits` 中的第二个标量极限，涵盖所有无穷迹，
并允许零值理想为整个代数或零理想。 -/
theorem scale_infty_limit (τ : ExtendedTrace A) :
    CanonicalConvergence A atTop (fun r : ℝ≥0 => τ.scale r) τ.zeroIdeal.weight := by
  rw [zeroIdeal_weight]
  apply canonicalConvergence_of_pointwise
  intro a
  by_cases ha : τ a = 0
  · simpa only [scale_apply, supportWeight_apply, ha, ite_true, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · have ht : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_coe_nhds_top.mpr tendsto_id
    have hm := ENNReal.Tendsto.mul_const ht (b := τ a) (Or.inl ENNReal.top_ne_zero)
    simpa only [scale_apply, supportWeight_apply, ite_eq_right ha, ENNReal.top_mul ha] using hm

end ExtendedTrace


namespace ExtendedTrace

lemma scale_zero (τ : ExtendedTrace A) : τ.scale 0 = zero := by
  apply ext
  intro a
  simp only [scale_apply, ENNReal.coe_zero, zero_mul, zero_apply]

end ExtendedTrace

/-- 扩展迹锥之间的等价，在两个方向上都保持加法、零元、正标量
乘法和典范收敛性。
-/
structure TraceConeEquiv (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (B : Type v) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] where
  toEquiv : ExtendedTrace A ≃ ExtendedTrace B
  map_add : ∀ τ σ, toEquiv (τ.add σ) = (toEquiv τ).add (toEquiv σ)
  map_zero : toEquiv ExtendedTrace.zero = ExtendedTrace.zero
  map_scale : ∀ (r : ℝ≥0), 0 < r → ∀ τ, toEquiv (τ.scale r) = (toEquiv τ).scale r
  continuous_toFun : PreservesCanonicalConvergence toEquiv
  continuous_invFun : PreservesCanonicalConvergence toEquiv.symm

namespace TraceConeEquiv

variable (F : TraceConeEquiv A B)

lemma map_scale_all (r : ℝ≥0) (τ : ExtendedTrace A) :
    F.toEquiv (τ.scale r) = (F.toEquiv τ).scale r := by
  by_cases hr : r = 0
  · subst r
    rw [ExtendedTrace.scale_zero, ExtendedTrace.scale_zero, F.map_zero]
  · exact F.map_scale r (pos_iff_ne_zero.mpr hr) τ

/-- 由迹锥等价诱导的具体的理想偏序集同构。 -/
def idealOrderIso : ClosedIdeal A ≃o ClosedIdeal B :=
  closedIdealOrderEquivOfAdditive F.toEquiv F.map_add

lemma idealOrderIso_weight (I : ClosedIdeal A) :
    (F.idealOrderIso I).weight = F.toEquiv I.weight :=
  closedIdealEquivOfAdditive_weight F.toEquiv F.map_add I

/-- 标量趋于零时的极限表明，诱导的理想对应将两边的有限值理想相互配对，
其中也包括有限值理想为真理想或零理想的权。 -/
theorem idealOrderIso_finIdeal (τ : ExtendedTrace A) :
    F.idealOrderIso τ.finIdeal = (F.toEquiv τ).finIdeal := by
  apply ClosedIdeal.weight_injective
  rw [F.idealOrderIso_weight]
  have hc := F.continuous_toFun.net (𝓝[>] (0 : ℝ≥0))
    (fun r => τ.scale r) τ.finIdeal.weight τ.scale_zero_limit
  simp only [Function.comp_def, F.map_scale_all] at hc
  exact canonicalConvergence_unique _ _ hc (F.toEquiv τ).scale_zero_limit

/-- 标量趋于无穷大时的极限表明，同一个理想对应也将两边的零值理想相互配对。
这里没有对迹施加任何有限性限制。 -/
theorem idealOrderIso_zeroIdeal (τ : ExtendedTrace A) :
    F.idealOrderIso τ.zeroIdeal = (F.toEquiv τ).zeroIdeal := by
  apply ClosedIdeal.weight_injective
  rw [F.idealOrderIso_weight]
  have hc := F.continuous_toFun.net atTop
    (fun r : ℝ≥0 => τ.scale r) τ.zeroIdeal.weight τ.scale_infty_limit
  simp only [Function.comp_def, F.map_scale_all] at hc
  exact canonicalConvergence_unique _ _ hc (F.toEquiv τ).scale_infty_limit

end TraceConeEquiv
end TraceConeClassification

end

end OAI

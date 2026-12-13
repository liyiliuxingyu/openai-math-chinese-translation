import OAI.Algebra.DepthFive.PairingPartition
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 四条路径的精确配对类两两不交。去掉对角型的
不等约束会扩大每个类，因而使所有非负
加权二阶矩之和不减。 -/

noncomputable section
open scoped BigOperators

namespace Problem335.MomentPairing

open Pairings

/-- 端点固定的路径在同一层中的四个边坐标。 -/
def layerLabels {γ : Type*} {L : ℕ} (endpoint : γ)
    (x : Fin L → Labels γ) (t : Fin (L + 1)) : Labels (γ × γ) :=
  zipLabels (closePaths endpoint x t.castSucc) (closePaths endpoint x t.succ)

/-- 四个带符号平移的相容性，在每层分别表述。 -/
def Compatible {γ : Type*} {L : ℕ} (endpoint : γ) (x : Fin L → Labels γ) : Prop :=
  ∀ t : Fin (L + 1),
    Finsupp.single (layerLabels endpoint x t).p (1 : ℤ) -
        Finsupp.single (layerLabels endpoint x t).q 1 =
      Finsupp.single (layerLabels endpoint x t).r 1 -
        Finsupp.single (layerLabels endpoint x t).s 1

instance compatibleDecidable {γ : Type*} [DecidableEq γ] {L : ℕ}
    (endpoint : γ) (x : Fin L → Labels γ) : Decidable (Compatible endpoint x) := by
  unfold Compatible
  infer_instance

/-- 将差为零的情形归入普通类，其余所有相容的
坐标差都归入对角类。 -/
def classifyLayer {γ : Type*} (x : Labels γ) : Kind := by
  classical
  exact if x.p = x.q then .normal else .diagonal

lemma classifyLayer_exact {γ : Type*} (x : Labels γ)
    (h : Finsupp.single x.p (1 : ℤ) - Finsupp.single x.q 1 =
      Finsupp.single x.r 1 - Finsupp.single x.s 1) :
    ExactRespects (classifyLayer x) x := by
  classical
  rcases (coordinate_difference_eq_iff_exclusive x.p x.q x.r x.s).mp h with hN | hD
  · simpa [classifyLayer, hN.1, ExactRespects] using hN
  · simpa [classifyLayer, hD.2.2, ExactRespects] using hD

lemma classifyLayer_eq_of_exact {γ : Type*} (x : Labels γ) (τ : Kind)
    (h : ExactRespects τ x) : classifyLayer x = τ := by
  classical
  cases τ
  · simp [classifyLayer, h.1]
  · simp [classifyLayer, h.2.2]

/-- 与相容四元组对应的唯一精确配对字。 -/
def classifyWord {γ : Type*} {L : ℕ} (endpoint : γ)
    (x : Fin L → Labels γ) : Fin (L + 1) → Kind :=
  fun t => classifyLayer (layerLabels endpoint x t)

lemma classifyWord_exact {γ : Type*} {L : ℕ} (endpoint : γ)
    (x : Fin L → Labels γ) (hx : Compatible endpoint x) :
    ∀ t, ExactRespects (classifyWord endpoint x t) (layerLabels endpoint x t) :=
  fun t => classifyLayer_exact _ (hx t)

/-- 忘去对角层上的不重合要求，将每个相容四元组
嵌入其对应的放宽后的类。 -/
def toRelaxed {γ : Type*} {L : ℕ} (endpoint : γ)
    (x : {x : Fin L → Labels γ // Compatible endpoint x}) :
    RelaxedPaths γ endpoint (classifyWord endpoint x.1) :=
  ⟨x.1, fun t => (classifyWord_exact endpoint x.1 x.2 t).respects⟩

/-- 此编码保留四条路径的全部信息，也保留它们的配对字。 -/
def relaxedEncoding {γ : Type*} {L : ℕ} (endpoint : γ) :
    {x : Fin L → Labels γ // Compatible endpoint x} →
      Σ τ : Fin (L + 1) → Kind, RelaxedPaths γ endpoint τ :=
  fun x => ⟨classifyWord endpoint x.1, toRelaxed endpoint x⟩

lemma relaxedEncoding_injective {γ : Type*} {L : ℕ} (endpoint : γ) :
    Function.Injective (relaxedEncoding (L := L) endpoint) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : Σ τ : Fin (L + 1) → Kind,
    RelaxedPaths γ endpoint τ => z.2.1) h

/-- 只要赋予各放宽类的权重非负，在精确类上求和
便不超过在全部放宽类上求和的结果。 -/
theorem sum_exact_le_sum_relaxed {γ : Type*} [Fintype γ] [DecidableEq γ] {L : ℕ} (endpoint : γ)
    (W : (τ : Fin (L + 1) → Kind) → RelaxedPaths γ endpoint τ → ℝ)
    (hW : ∀ τ x, 0 ≤ W τ x) :
    (∑ x : {x : Fin L → Labels γ // Compatible endpoint x},
      W (classifyWord endpoint x.1) (toRelaxed endpoint x)) ≤
      ∑ τ : Fin (L + 1) → Kind, ∑ x : RelaxedPaths γ endpoint τ, W τ x := by
  classical
  let f := relaxedEncoding (L := L) endpoint
  let weight : (Σ τ : Fin (L + 1) → Kind, RelaxedPaths γ endpoint τ) → ℝ :=
    fun y => W y.1 y.2
  calc
    _ = ∑ y ∈ Finset.univ.image f, weight y := by
      rw [Finset.sum_image]
      · rfl
      · intro x _ y _ h
        exact relaxedEncoding_injective endpoint h
    _ ≤ ∑ y, weight y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro y _ _
      exact hW y.1 y.2
    _ = _ := Fintype.sum_sigma _

/-- 普通配对保留其坐标重合因子。对角配对
即使去掉了不等约束，也保留指定的常数。 -/
def layerWeight {γ : Type*} (c : ℝ) (τ : Kind) (x : Labels γ) : ℝ := by
  classical
  exact match τ with
    | .normal => 1 + c * (if x.p = x.r then 1 else 0)
    | .diagonal => c

lemma layerWeight_nonneg {γ : Type*} {c : ℝ} (hc : 0 ≤ c)
    (τ : Kind) (x : Labels γ) : 0 ≤ layerWeight c τ x := by
  classical
  cases τ <;> simp only [layerWeight]
  · positivity
  · exact hc

/-- 原稿中归一化的局部几何权重的乘积。 -/
def pathWeight {γ : Type*} {L : ℕ} (isV : Fin (L + 1) → Bool)
    (α β : ℝ) (endpoint : γ) (τ : Fin (L + 1) → Kind)
    (x : Fin L → Labels γ) : ℝ :=
  ∏ t, layerWeight (if isV t then α⁻¹ else β) (τ t) (layerLabels endpoint x t)

lemma pathWeight_nonneg {γ : Type*} {L : ℕ} (isV : Fin (L + 1) → Bool)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (endpoint : γ)
    (τ : Fin (L + 1) → Kind) (x : Fin L → Labels γ) :
    0 ≤ pathWeight isV α β endpoint τ x := by
  apply Finset.prod_nonneg
  intro t _
  apply layerWeight_nonneg
  split <;> positivity

/-- 四路径二阶矩证明中精确的加权放宽步骤。 -/
theorem sum_compatible_pathWeight_le {γ : Type*} [Fintype γ] [DecidableEq γ] {L : ℕ}
    (isV : Fin (L + 1) → Bool) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (endpoint : γ) :
    (∑ x : {x : Fin L → Labels γ // Compatible endpoint x},
      pathWeight isV α β endpoint (classifyWord endpoint x.1) x.1) ≤
    ∑ τ : Fin (L + 1) → Kind, ∑ x : RelaxedPaths γ endpoint τ,
      pathWeight isV α β endpoint τ x.1 := by
  have hc (x : Fin L → Labels γ) : classifyWord endpoint x =
      (fun t => Pairings.classify (Pairings.layerLabels endpoint x t)) := by
    classical
    funext t
    unfold classifyWord classifyLayer Pairings.classify layerLabels Pairings.layerLabels
    split_ifs <;> rfl
  simp_rw [hc]
  exact Pairings.sum_compatiblePaths_le_sum_relaxedPaths endpoint
    (fun τ x => pathWeight isV α β endpoint τ x)
    (fun τ x => pathWeight_nonneg isV hα hβ endpoint τ x)


/-- 逐项的占用数矩上界可以在放宽配对的不等约束之前求和。
这里并未假设各占用数相互独立。 -/
theorem sum_occupation_bound_le_relaxed {γ : Type*} [Fintype γ] [DecidableEq γ] {L : ℕ}
    (isV : Fin (L + 1) → Bool) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (endpoint : γ) (W : (Fin L → Labels γ) → ℝ)
    (hlocal : ∀ x, Compatible endpoint x →
      W x ≤ pathWeight isV α β endpoint (classifyWord endpoint x) x) :
    (∑ x : {x : Fin L → Labels γ // Compatible endpoint x}, W x.1) ≤
    ∑ τ : Fin (L + 1) → Kind, ∑ x : RelaxedPaths γ endpoint τ,
      pathWeight isV α β endpoint τ x.1 := by
  calc
    _ ≤ ∑ x : {x : Fin L → Labels γ // Compatible endpoint x},
        pathWeight isV α β endpoint (classifyWord endpoint x.1) x.1 := by
      apply Finset.sum_le_sum
      intro x _
      exact hlocal x.1 x.2
    _ ≤ _ := sum_compatible_pathWeight_le isV hα hβ endpoint

end Problem335.MomentPairing

end

end OAI

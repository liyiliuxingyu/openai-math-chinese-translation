import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335
namespace IndependentCoordinates

/-- 有限类型上的均匀平均值，空类型的平均值规定为零。 -/
def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α


/-- 重新标号不改变有限均匀平均值。 -/
theorem average_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : average (fun x => f (e x)) = average f := by
  simp only [average, e.sum_comp, Fintype.card_congr e]

/-- 若坐标相互独立，则乘积的平均值分解为各因子平均值的乘积。 -/
theorem average_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → ℝ) :
    average (fun x : ∀ i, α i => ∏ i, f i (x i)) = ∏ i, average (f i) := by
  classical
  simp only [average, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]
  congr 1
  exact (Fintype.prod_sum f).symm

/-- 按分组函数的纤维重新组织坐标。 -/
def fiberAssignmentEquiv {σ ι α : Type*} (group : σ → ι) :
    (σ → α) ≃ (∀ i, {s // group s = i} → α) :=
  (Equiv.piCongrLeft (fun _ : σ => α) (Equiv.sigmaFiberEquiv group)).symm.trans
    (Equiv.piCurry (fun _ _ => α))

@[simp] theorem fiberAssignmentEquiv_apply {σ ι α : Type*} (group : σ → ι)
    (x : σ → α) (i : ι) (s : {s // group s = i}) :
    fiberAssignmentEquiv group x i s = x s := rfl

/-- 依赖于互不相交的坐标组的各因子在均匀平均下相互独立。
未使用的组也可以纳入计算，只需把对应因子设为一。 -/
theorem average_grouped_prod {σ ι α : Type*}
    [Fintype σ] [Fintype ι] [Fintype α] [DecidableEq σ] [DecidableEq ι]
    (group : σ → ι) (f : ∀ i, ({s // group s = i} → α) → ℝ) :
    average (fun x : σ → α => ∏ i, f i (fun s => x s)) =
      ∏ i, average (f i) := by
  calc
    _ = average (fun x : ∀ i, ({s // group s = i} → α) => ∏ i, f i (x i)) :=
      average_equiv (fiberAssignmentEquiv group) _
    _ = _ := average_prod f

/-- 一对相互独立且均匀分布的标号相同的概率为 `1 / card α`。 -/
theorem average_pair_eq {α : Type*} [Fintype α] [DecidableEq α] :
    average (fun x : α × α => if x.1 = x.2 then (1 : ℝ) else 0) =
      (Fintype.card α : ℝ)⁻¹ := by
  rw [average, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, Nat.cast_mul]
  by_cases h : (Fintype.card α : ℝ) = 0
  · simp [h]
  · field_simp

theorem average_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

theorem average_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  simp [average, Fintype.card_ne_zero]

theorem average_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    average (fun x => c * f x) = c * average f := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

/-- 两个标号相同这一事件的示性函数。 -/
def pairEq {α : Type*} [DecidableEq α] (x : α × α) : ℝ :=
  if x.1 = x.2 then 1 else 0

/-- `card κ` 对相互独立的标号同时在各对内相同。 -/
def allPairsEq {κ α : Type*} [Fintype κ] [DecidableEq α]
    (x : κ → α × α) : ℝ := ∏ i, pairEq (x i)

theorem average_allPairsEq {κ α : Type*} [Fintype κ] [Fintype α]
    [DecidableEq κ] [DecidableEq α] :
    average (allPairsEq (κ := κ) (α := α)) =
      (Fintype.card α : ℝ)⁻¹ ^ Fintype.card κ := by
  rw [show allPairsEq (κ := κ) (α := α) =
    (fun x : κ → α × α => ∏ i, pairEq (x i)) from rfl, average_prod]
  simp only [Finset.prod_const, Finset.card_univ]
  exact congrArg (fun z : ℝ => z ^ Fintype.card κ) (average_pair_eq (α := α))

theorem average_equality_correction {κ α : Type*} [Fintype κ] [Fintype α]
    [DecidableEq κ] [DecidableEq α] [Nonempty α] (c : ℝ) :
    average (fun x : κ → α × α => 1 + c * allPairsEq x) =
      1 + c * (Fintype.card α : ℝ)⁻¹ ^ Fintype.card κ := by
  rw [average_add, average_const, average_const_mul, average_allPairsEq]

/-- 用于互不相邻的微分层的精确独立性恒等式。
`group` 的各个纤维是这些层互不相交的自由端点集。 -/
theorem average_grouped_equality_corrections {σ ι α : Type*}
    [Fintype σ] [Fintype ι] [Fintype α]
    [DecidableEq σ] [DecidableEq ι] [DecidableEq α] [Nonempty α]
    (group : σ → ι) (c : ι → ℝ) :
    average (fun x : σ → α × α =>
      ∏ i, (1 + c i * allPairsEq (fun s : {s // group s = i} => x s))) =
    ∏ i, (1 + c i * (Fintype.card α : ℝ)⁻¹ ^ Fintype.card {s // group s = i}) := by
  rw [average_grouped_prod group
    (fun i x => 1 + c i * allPairsEq x)]
  congr 1
  ext i
  exact average_equality_correction (c i)

/-- 分配给 `none` 的坐标未被使用，积分后可将其消去。 -/
theorem average_selected_grouped_prod {σ ι α : Type*}
    [Fintype σ] [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq σ] [DecidableEq ι]
    (group : σ → Option ι)
    (f : ∀ i, ({s // group s = some i} → α) → ℝ) :
    average (fun x : σ → α => ∏ i, f i (fun s => x s)) =
      ∏ i, average (f i) := by
  let F : ∀ o : Option ι, ({s // group s = o} → α) → ℝ := fun o =>
    match o with
    | none => fun _ => 1
    | some i => f i
  have h := average_grouped_prod group F
  simpa only [Fintype.prod_option, F, one_mul, average_const] using h

/-- 为选定的互不相交的端点组作相等性修正。其余顶点
可分配给 `none`，这些顶点上的选择不影响期望。 -/
theorem average_selected_equality_corrections {σ ι α : Type*}
    [Fintype σ] [Fintype ι] [Fintype α]
    [DecidableEq σ] [DecidableEq ι] [DecidableEq α] [Nonempty α]
    (group : σ → Option ι) (c : ι → ℝ) :
    average (fun x : σ → α × α =>
      ∏ i, (1 + c i * allPairsEq (fun s : {s // group s = some i} => x s))) =
    ∏ i, (1 + c i * (Fintype.card α : ℝ)⁻¹ ^
      Fintype.card {s // group s = some i}) := by
  rw [average_selected_grouped_prod group
    (fun i x => 1 + c i * allPairsEq x)]
  congr 1
  ext i
  exact average_equality_correction (c i)

/-- 未出现在被积函数中的额外独立坐标会消去。 -/
theorem average_ignore_right {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] (f : α → ℝ) :
    average (fun x : α × β => f x.1) = average f := by
  rw [average, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul, average]
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hα : (Fintype.card α : ℝ) = 0
  · simp [hα]
  · field_simp

/-- 将全部赋值拆成在嵌入的坐标集上的取值与
在其补集上的取值两部分。 -/
def restrictAssignmentEquiv {σ τ α : Type*} (j : τ → σ)
    (hj : Function.Injective j) :
    (σ → α) ≃ (τ → α) × ({s // s ∉ Set.range j} → α) := by
  classical
  let e : τ ⊕ {s // s ∉ Set.range j} ≃ σ :=
    ((Equiv.ofInjective j hj).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl (fun s => s ∈ Set.range j))
  exact (Equiv.piCongrLeft (fun _ : σ => α) e).symm.trans
    (Equiv.sumPiEquivProdPi (fun _ => α))

@[simp] theorem restrictAssignmentEquiv_fst {σ τ α : Type*} (j : τ → σ)
    (hj : Function.Injective j) (x : σ → α) (t : τ) :
    (restrictAssignmentEquiv j hj x).1 t = x (j t) := rfl

/-- 均匀赋值限制到任意坐标子集后仍为均匀赋值。 -/
theorem average_precomp_injective {σ τ α : Type*}
    [Fintype σ] [Fintype τ] [Fintype α] [Nonempty α]
    [DecidableEq σ] [DecidableEq τ]
    (j : τ → σ) (hj : Function.Injective j) (f : (τ → α) → ℝ) :
    average (fun x : σ → α => f (fun t => x (j t))) = average f := by
  classical
  calc
    _ = average (fun x : (τ → α) × ({s // s ∉ Set.range j} → α) => f x.1) :=
      average_equiv (restrictAssignmentEquiv j hj) _
    _ = _ := average_ignore_right f

/-- 以依赖和类型为指标的标号族是各纤维上标号族的乘积。 -/
theorem average_sigma_prod {ι α : Type*} {κ : ι → Type*}
    [Fintype ι] [Fintype α] [∀ i, Fintype (κ i)]
    [DecidableEq ι] [∀ i, DecidableEq (κ i)]
    (f : ∀ i, (κ i → α) → ℝ) :
    average (fun x : (Σ i, κ i) → α => ∏ i, f i (fun t => x ⟨i, t⟩)) =
      ∏ i, average (f i) := by
  let e := Equiv.piCurry (α := ι) (β := κ) (fun _ _ => α)
  have h := average_equiv e (fun x : ∀ i, κ i → α => ∏ i, f i (x i))
  change average (fun x : (Σ i, κ i) → α => ∏ i, f i (fun t => x ⟨i, t⟩)) = _ at h
  exact h.trans (average_prod f)

/-- 若有限个因子所依赖的各组坐标互不相交且以单射嵌入，
则均匀平均可按因子分解。 -/
theorem average_embedded_prod {σ ι α : Type*} {κ : ι → Type*}
    [Fintype σ] [Fintype ι] [Fintype α] [∀ i, Fintype (κ i)] [Nonempty α]
    [DecidableEq σ] [DecidableEq ι] [∀ i, DecidableEq (κ i)]
    (j : ∀ i, κ i → σ) (hj : Function.Injective (Sigma.uncurry j))
    (f : ∀ i, (κ i → α) → ℝ) :
    average (fun x : σ → α => ∏ i, f i (fun t => x (j i t))) =
      ∏ i, average (f i) := by
  have h := average_precomp_injective (Sigma.uncurry j) hj
    (fun x : (Σ i, κ i) → α => ∏ i, f i (fun t => x ⟨i, t⟩))
  exact h.trans (average_sigma_prod f)

/-- 两两不交的子集给出一族合起来为单射的坐标包含映射。 -/
theorem sigma_val_injective {σ ι : Type*} (s : ι → Finset σ)
    (hs : Pairwise (fun i j => Disjoint (s i) (s j))) :
    Function.Injective (fun x : Σ i, s i => (x.2 : σ)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hxy
  change (x : σ) = (y : σ) at hxy
  have hij : i = j := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hs hne)) x.property (hxy.symm ▸ y.property)
  subst j
  have h : x = y := Subtype.ext hxy
  subst y
  rfl

/-- 分别依赖于两两不交的有限坐标集的因子相互独立。 -/
theorem average_disjoint_finset_prod {σ ι α : Type*}
    [Fintype σ] [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq σ] [DecidableEq ι]
    (s : ι → Finset σ) (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    (f : ∀ i, (s i → α) → ℝ) :
    average (fun x : σ → α => ∏ i, f i (fun t => x t)) =
      ∏ i, average (f i) := by
  exact average_embedded_prod (fun i (t : s i) => (t : σ))
    (sigma_val_injective s hs) f

/-- 自由端点集两两不交时的端点重合平均值。 -/
theorem average_disjoint_equality_corrections {σ ι α : Type*}
    [Fintype σ] [Fintype ι] [Fintype α]
    [DecidableEq σ] [DecidableEq ι] [DecidableEq α] [Nonempty α]
    (s : ι → Finset σ) (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    (c : ι → ℝ) :
    average (fun x : σ → α × α =>
      ∏ i, (1 + c i * allPairsEq (fun t : s i => x t))) =
    ∏ i, (1 + c i * (Fintype.card α : ℝ)⁻¹ ^ (s i).card) := by
  rw [average_disjoint_finset_prod s hs
    (fun i x => 1 + c i * allPairsEq x)]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Fintype.card_coe] using
    (average_equality_correction (κ := s i) (α := α) (c i))

/-- 限制到嵌入坐标集的依赖坐标版本。 -/
def restrictDependentAssignmentEquiv {σ τ : Type*} (β : σ → Type*)
    (j : τ → σ) (hj : Function.Injective j) :
    (∀ s, β s) ≃ (∀ t, β (j t)) × (∀ s : {s // s ∉ Set.range j}, β s) := by
  classical
  let e : τ ⊕ {s // s ∉ Set.range j} ≃ σ :=
    ((Equiv.ofInjective j hj).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl (fun s => s ∈ Set.range j))
  exact (Equiv.piCongrLeft β e).symm.trans
    (Equiv.sumPiEquivProdPi (fun z => β (e z)))

@[simp] theorem restrictDependentAssignmentEquiv_fst {σ τ : Type*}
    (β : σ → Type*) (j : τ → σ) (hj : Function.Injective j)
    (x : ∀ s, β s) (t : τ) :
    (restrictDependentAssignmentEquiv β j hj x).1 t = x (j t) := rfl

/-- 均匀有限乘积分布的边缘分布也是均匀的，允许不同顶点
具有不同的坐标类型。 -/
theorem average_precomp_injective_dependent {σ τ : Type*} {β : σ → Type*}
    [Fintype σ] [Fintype τ] [∀ s, Fintype (β s)] [∀ s, Nonempty (β s)]
    [DecidableEq σ] [DecidableEq τ]
    (j : τ → σ) (hj : Function.Injective j) (f : (∀ t, β (j t)) → ℝ) :
    average (fun x : ∀ s, β s => f (fun t => x (j t))) = average f := by
  classical
  calc
    _ = average (fun x : (∀ t, β (j t)) ×
        (∀ s : {s // s ∉ Set.range j}, β s) => f x.1) :=
      average_equiv (restrictDependentAssignmentEquiv β j hj) _
    _ = _ := average_ignore_right f

theorem average_sigma_prod_dependent {ι : Type*} {κ : ι → Type*}
    {β : (Σ i, κ i) → Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] [∀ s, Fintype (β s)]
    [DecidableEq ι] [∀ i, DecidableEq (κ i)]
    (f : ∀ i, (∀ t : κ i, β ⟨i,t⟩) → ℝ) :
    average (fun x : ∀ s, β s => ∏ i, f i (fun t => x ⟨i,t⟩)) =
      ∏ i, average (f i) := by
  let e := Equiv.piCurry (fun i (t : κ i) => β ⟨i,t⟩)
  have h := average_equiv e (fun x : ∀ i, ∀ t : κ i, β ⟨i,t⟩ => ∏ i, f i (x i))
  change average (fun x : ∀ s, β s => ∏ i, f i (fun t => x ⟨i,t⟩)) = _ at h
  exact h.trans (average_prod f)

theorem average_embedded_prod_dependent {σ ι : Type*} {κ : ι → Type*}
    {β : σ → Type*}
    [Fintype σ] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ s, Fintype (β s)] [∀ s, Nonempty (β s)]
    [DecidableEq σ] [DecidableEq ι] [∀ i, DecidableEq (κ i)]
    (j : ∀ i, κ i → σ) (hj : Function.Injective (Sigma.uncurry j))
    (f : ∀ i, (∀ t : κ i, β (j i t)) → ℝ) :
    average (fun x : ∀ s, β s => ∏ i, f i (fun t => x (j i t))) =
      ∏ i, average (f i) := by
  have h := average_precomp_injective_dependent (β := β) (Sigma.uncurry j) hj
    (fun x : ∀ s : Σ i, κ i, β (j s.1 s.2) => ∏ i, f i (fun t => x ⟨i,t⟩))
  exact h.trans (average_sigma_prod_dependent
    (β := fun s : Σ i, κ i => β (j s.1 s.2)) f)

/-- 即使各顶点的字母表不同，互不相交的坐标族仍然相互独立。 -/
theorem average_disjoint_finset_prod_dependent {σ ι : Type*} {β : σ → Type*}
    [Fintype σ] [Fintype ι] [∀ s, Fintype (β s)] [∀ s, Nonempty (β s)]
    [DecidableEq σ] [DecidableEq ι]
    (s : ι → Finset σ) (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    (f : ∀ i, (∀ t : s i, β t) → ℝ) :
    average (fun x : ∀ s, β s => ∏ i, f i (fun t => x t)) =
      ∏ i, average (f i) := by
  exact average_embedded_prod_dependent (fun i (t : s i) => (t : σ))
    (sigma_val_injective s hs) f

end IndependentCoordinates
end Problem335

end

end OAI

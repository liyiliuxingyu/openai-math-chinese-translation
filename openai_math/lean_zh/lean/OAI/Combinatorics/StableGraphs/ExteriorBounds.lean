import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 外代数单项式、颜色计数与有限稳定图的界

颜色关联集为各颜色三元组中的位置提供指标。按字典序枚举
这个集合即可定义颜色词，并据此计算各颜色的出现次数和
保持该词不变的置换数。外代数构造证明了乘以阶乘因子的
单项式非零，未计算检测器的取值。

这里未定义分层类 `Y`、它的各种实现、Pixton 关系张成的空间、检测器配对
和几何消失条件。因此，这些组合结果并未断言
几何主定理或上同调推论成立。
-/

noncomputable section

open scoped BigOperators

namespace PixtonChow

/-! ## 所提例子的数值参数 -/

def genus : ℕ := 10 ^ 60

/-- 通过下降阶乘公式计算，以免在 `10^60` 处展开帕斯卡递推。
`entryCount_eq_choose` 证明计算结果等于指定值。 -/
def entryCount : ℕ := genus.descFactorial 3 / 6

theorem entryCount_eq_choose : entryCount = genus.choose 3 := by
  rw [entryCount, Nat.choose_eq_descFactorial_div_factorial]
  rfl

def markingCount : ℕ := 3 * entryCount

/-- 参数所需的初等数值界。 -/
theorem parameter_bounds (g d : ℕ) (hg : 2 ≤ g) :
    2 < 2 * g + 3 * d ∧ 2 * d < 3 * g - 3 + 3 * d := by
  omega

/-- 原文中特定参数对的稳定性，表述为 `2g + n > 2`。 -/
theorem parameters_stable : 2 < 2 * genus + markingCount :=
  (parameter_bounds genus entryCount (by norm_num [genus])).1

/-- 所提余维数小于模空间的维数。由此无法推断
分层代数中相应元素的存在性或次数。 -/
theorem proposed_codimension_lt_dimension :
    2 * entryCount < 3 * genus - 3 + markingCount :=
  (parameter_bounds genus entryCount (by norm_num [genus])).2

/-! ## 三元组、关联与颜色词的稳定子群 -/

/-- 由三个不同颜色组成的集合，将其排序即得到唯一的递增三元组。 -/
abbrev Triple (g : ℕ) := Set.powersetCard (Fin g) 3

/-- 每个位置由一个三元组及其中的一个颜色共同标识。 -/
abbrev ColorSlot (g : ℕ) := (s : Triple g) × {c : Fin g // c ∈ s.val}

/-- 一个位置上的颜色。 -/
def incidenceColor {g : ℕ} (p : ColorSlot g) : Fin g := p.2.val

theorem triple_card (g : ℕ) : Fintype.card (Triple g) = g.choose 3 := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
  simp

/-- 每个块恰含三个位置。 -/
theorem block_card {g : ℕ} (s : Triple g) :
    Fintype.card {c : Fin g // c ∈ s.val} = 3 := by
  simpa only [Fintype.card_coe] using Set.powersetCard.card_eq s

theorem colorSlot_card (g : ℕ) : Fintype.card (ColorSlot g) = 3 * g.choose 3 := by
  rw [Fintype.card_sigma]
  simp_rw [block_card]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, triple_card, mul_comm]

/-- 在 `incidenceColor` 的一个纤维中，遗忘对指定颜色的选取后，
恰好得到包含该颜色的所有三元组。 -/
def colorFiberEquiv {g : ℕ} (c : Fin g) :
    {p : ColorSlot g // incidenceColor p = c} ≃ {s : Triple g // c ∈ s.val} where
  toFun p := ⟨p.val.1, by
    have h : incidenceColor p.val ∈ p.val.1.val := p.val.2.prop
    simpa only [p.prop] using h⟩
  invFun s := ⟨⟨s.val, ⟨c, s.prop⟩⟩, rfl⟩
  left_inv p := by
    rcases p with ⟨⟨s, ⟨d, hd⟩⟩, he⟩
    change d = c at he
    subst d
    rfl
  right_inv _ := rfl

/-- 等价地表述为由 `{c}` 的所有三元素超集构成的有限集。 -/
def containingTripleEquiv {g : ℕ} (c : Fin g) :
    {s : Triple g // c ∈ s.val} ≃
      {s // s ∈ ((Finset.univ : Finset (Fin g)).powersetCard 3).filter
        ({c} ⊆ ·)} where
  toFun s := ⟨s.val.val, by simp [s.prop]⟩
  invFun s := ⟨⟨s.val, by simpa using (Finset.mem_filter.mp s.prop).1⟩,
    by simpa using (Finset.mem_filter.mp s.prop).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 每种颜色恰好属于 `choose (g-1) 2` 个三元组。 -/
theorem containingTriple_card {g : ℕ} (c : Fin g) :
    Fintype.card {s : Triple g // c ∈ s.val} = (g - 1).choose 2 := by
  rw [Fintype.card_congr (containingTripleEquiv c), Fintype.card_coe]
  simpa using Finset.card_filter_powersetCard_subset
    ({c} : Finset (Fin g)) Finset.univ 3 (Finset.subset_univ _) (by simp)

theorem colorFiber_card {g : ℕ} (c : Fin g) :
    Fintype.card {p : ColorSlot g // incidenceColor p = c} = (g - 1).choose 2 := by
  rw [Fintype.card_congr (colorFiberEquiv c), containingTriple_card]

/-- 保持各位置颜色不变的位置置换。 -/
abbrev ColorStabilizer (g : ℕ) :=
  {p : Equiv.Perm (ColorSlot g) // incidenceColor ∘ p = incidenceColor}

/-- `eq:detector-candidate-value` 中出现的阶乘重数。
这里只计算置换数，未断言任何涉及检测器的等式成立。 -/
theorem colorStabilizer_card (g : ℕ) :
    Fintype.card (ColorStabilizer g) = ((g - 1).choose 2).factorial ^ g := by
  classical
  rw [DomMulAct.stabilizer_card]
  simp [colorFiber_card]

/-- 无论如何枚举位置，计数结果都不变，包括采用
定义 `def:candidate` 中的字典序枚举。 -/
theorem reindexed_stabilizer_card (g : ℕ) {A : Type*} [Fintype A] [DecidableEq A]
    (e : A ≃ ColorSlot g) :
    Fintype.card {p : Equiv.Perm A // (incidenceColor ∘ e) ∘ p = incidenceColor ∘ e} =
      ((g - 1).choose 2).factorial ^ g := by
  classical
  rw [DomMulAct.stabilizer_card]
  have h (c : Fin g) : Fintype.card {a : A // incidenceColor (e a) = c} =
      (g - 1).choose 2 := by
    calc
      _ = Fintype.card {p : ColorSlot g // incidenceColor p = c} :=
        Fintype.card_congr (e.subtypeEquivOfSubtype)
      _ = _ := colorFiber_card c
  simp only [Function.comp_apply, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## 按字典序得到的颜色词本身 -/

/-- 对表示各三元组的已排序列表所取的字典序。 -/
@[instance_reducible] def tripleLexOrder (g : ℕ) : LinearOrder (Triple g) :=
  LinearOrder.lift' (fun s : Triple g => s.val.sort (· ≤ ·)) (by
    intro s t h
    apply Subtype.ext
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset h)

section OrderedTriples

local instance (g : ℕ) : LinearOrder (Triple g) := tripleLexOrder g

/-- 按字典序从小到大枚举所有三色块。 -/
def tripleEnumeration (g : ℕ) : Fin (g.choose 3) ≃ Triple g :=
  (Fintype.orderIsoFinOfCardEq (Triple g) (triple_card g)).toEquiv

/-- 每个块内按颜色递增的顺序枚举。 -/
def blockSlotEquiv (g : ℕ) : Fin (g.choose 3) × Fin 3 ≃ ColorSlot g :=
  (Equiv.sigmaEquivProd (Fin (g.choose 3)) (Fin 3)).symm |>.trans
    ((Equiv.sigmaCongrRight fun j =>
      ((tripleEnumeration g j).val.orderIsoOfFin
        (Set.powersetCard.card_eq _)).toEquiv) |>.trans
      (Equiv.sigmaCongrLeft (β := fun s : Triple g => {c : Fin g // c ∈ s.val})
        (tripleEnumeration g)))

/-- 前三个位置对应字典序中的第一个块，依此类推。 -/
def orderedSlotEquiv (g : ℕ) : Fin (3 * g.choose 3) ≃ ColorSlot g :=
  ((Fin.castOrderIso (Nat.mul_comm 3 (g.choose 3))).toEquiv.trans
    finProdFinEquiv.symm).trans (blockSlotEquiv g)

/-- 将各递增三元组依次拼接，颜色编号采用 `0,...,g-1`，
不用 `1,...,g`。 -/
def colorWord (g : ℕ) : Fin (3 * g.choose 3) → Fin g :=
  incidenceColor ∘ orderedSlotEquiv g

theorem colorWord_fiber_card {g : ℕ} (c : Fin g) :
    Fintype.card {j : Fin (3 * g.choose 3) // colorWord g j = c} =
      (g - 1).choose 2 := by
  calc
    _ = Fintype.card {p : ColorSlot g // incidenceColor p = c} :=
      Fintype.card_congr (orderedSlotEquiv g).subtypeEquivOfSubtype
    _ = _ := colorFiber_card c

theorem colorWord_stabilizer_card (g : ℕ) :
    Fintype.card {p : Equiv.Perm (Fin (3 * g.choose 3)) //
      colorWord g ∘ p = colorWord g} = ((g - 1).choose 2).factorial ^ g :=
  reindexed_stabilizer_card g (orderedSlotEquiv g)

end OrderedTriples

/-! ## 非零的外代数单项式（不计算检测器的取值） -/

/-- 在任意指定的一组生成元上构造的外代数。 -/
abbrev ExteriorCoefficients (I : Type*) := ExteriorAlgebra ℚ (I →₀ ℚ)

/-- 以 `i` 为指标的生成元。 -/
def theta {I : Type*} (i : I) : ExteriorCoefficients I :=
  ExteriorAlgebra.ι ℚ (Finsupp.single i 1)

/-- 按给定的递增顺序取所有生成元的乘积。 -/
def topExteriorProduct (I : Type*) [Fintype I] [LinearOrder I] :
    ExteriorCoefficients I :=
  ExteriorAlgebra.ιMulti_family ℚ (Fintype.card I)
    (Finsupp.basisSingleOne : Module.Basis I ℚ (I →₀ ℚ))
    ⟨Finset.univ, by simp⟩

theorem topExteriorProduct_eq_ordered_product (I : Type*) [Fintype I] [LinearOrder I] :
    topExteriorProduct I =
      (List.ofFn (fun k : Fin (Fintype.card I) =>
        theta ((Finset.univ : Finset I).orderEmbOfFin Finset.card_univ k))).prod := by
  rfl

/-- 证明该有序单项式就是外代数中的一个基向量，
从而无须假设它非零。 -/
theorem topExteriorProduct_eq_basis (I : Type*) [Fintype I] [LinearOrder I] :
    topExteriorProduct I =
      (Finsupp.basisSingleOne : Module.Basis I ℚ (I →₀ ℚ)).ExteriorAlgebra Finset.univ := by
  symm
  exact ExteriorAlgebra.basis_apply_ofCard _ Finset.card_univ

theorem topExteriorProduct_ne_zero (I : Type*) [Fintype I] [LinearOrder I] :
    topExteriorProduct I ≠ 0 := by
  rw [topExteriorProduct_eq_basis]
  exact Module.Basis.ne_zero _ _

/-- 所提检测器最终给出的单项式的标量倍在 `ℚ` 上非零。
它等于与 `t_n(Y)` 配对所得的值，这一关键断言尚未形式化。 -/
theorem factorial_multiple_topExteriorProduct_ne_zero (g : ℕ) (I : Type*)
    [Fintype I] [LinearOrder I] :
    (((((g - 1).choose 2).factorial : ℕ) : ℚ) ^ g) • topExteriorProduct I ≠ 0 := by
  apply smul_ne_zero
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · exact topExteriorProduct_ne_zero I

/-- 在第 3 节的外代数中，以按字典序排列的全部三元组
为指标的单项式 `Θ`。 -/
def candidateTheta (g : ℕ) : ExteriorCoefficients (Triple g) :=
  letI := tripleLexOrder g
  topExteriorProduct (Triple g)

theorem candidateTheta_ne_zero (g : ℕ) : candidateTheta g ≠ 0 := by
  let _ := tripleLexOrder g
  exact topExteriorProduct_ne_zero (Triple g)

/-- `eq:detector-candidate-value` 的右端去掉符号后非零。
这里并未断言它等于候选类的某个取值。 -/
theorem candidateTheta_multiple_ne_zero (g : ℕ) :
    (((((g - 1).choose 2).factorial : ℕ) : ℚ) ^ g) • candidateTheta g ≠ 0 := by
  let _ := tripleLexOrder g
  exact factorial_multiple_topExteriorProduct_ne_zero g (Triple g)

/-! ## 稳定图的关联数界

这里处理图的具体表示，尚未取图的同构类。
允许自环和重边。每条边的两条半边都
显式区分。这里没有定义分层代数的运算。
-/

/-- 每条边的两条半边以及带标号的腿。 -/
abbrev GraphFlag (E : Type*) (n : ℕ) := (E × Fin 2) ⊕ Fin n

/-- 图的具体表示中的无向邻接关系。 -/
def EdgeAdjacent {V E : Type*} {n : ℕ} (atVertex : GraphFlag E n → V)
    (u v : V) : Prop :=
  ∃ e : E, (atVertex (.inl (e, 0)) = u ∧ atVertex (.inl (e, 1)) = v) ∨
    (atVertex (.inl (e, 0)) = v ∧ atVertex (.inl (e, 1)) = u)

/-- 类型为 `(g,n)` 的有限连通稳定图，由顶点、边、
半边的关联关系和各顶点的非负亏格给出。用整数表述亏格等式，
以避免 `|E| - |V| + 1` 中的截断减法。 -/
structure StableGraph (g n : ℕ) (V E : Type*) [Fintype V] [Fintype E]
    [DecidableEq V] where
  atVertex : GraphFlag E n → V
  vertexGenus : V → ℕ
  connected : ∃ root : V, ∀ v : V, Relation.ReflTransGen (EdgeAdjacent atVertex) root v
  genus_eq : (∑ v, (vertexGenus v : ℤ)) + Fintype.card E - Fintype.card V + 1 = g
  stable : ∀ v : V, 0 < 2 * (vertexGenus v : ℤ) - 2 +
    Fintype.card {f : GraphFlag E n // atVertex f = v}

namespace StableGraph

variable {g n : ℕ} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- 与一个顶点关联的半边数，包括腿。 -/
def valence (Γ : StableGraph g n V E) (v : V) : ℕ :=
  Fintype.card {f : GraphFlag E n // Γ.atVertex f = v}

theorem sum_valence (Γ : StableGraph g n V E) :
    ∑ v, Γ.valence v = 2 * Fintype.card E + n := by
  unfold valence
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv Γ.atVertex)]
  simp only [GraphFlag, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- 对稳定性权重求和后，可消去各顶点的亏格。 -/
theorem sum_stability (Γ : StableGraph g n V E) :
    ∑ v, (2 * (Γ.vertexGenus v : ℤ) - 2 + Γ.valence v) = 2 * g - 2 + n := by
  have hv : ∑ v, (Γ.valence v : ℤ) = 2 * Fintype.card E + n := by
    exact_mod_cast Γ.sum_valence
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hv]
  linarith [Γ.genus_eq]

/-- 顶点数的通常上界，也适用于带标记的图。 -/
theorem vertex_bound (Γ : StableGraph g n V E) :
    (Fintype.card V : ℤ) ≤ 2 * g - 2 + n := by
  calc
    _ = ∑ _v : V, (1 : ℤ) := by simp
    _ ≤ ∑ v, (2 * (Γ.vertexGenus v : ℤ) - 2 + Γ.valence v) := by
      apply Finset.sum_le_sum
      intro v _
      have h := Γ.stable v
      change 0 < 2 * (Γ.vertexGenus v : ℤ) - 2 + Γ.valence v at h
      omega
    _ = _ := Γ.sum_stability

theorem edge_bound (Γ : StableGraph g n V E) :
    (Fintype.card E : ℤ) ≤ 3 * g - 3 + n := by
  have hnonneg : 0 ≤ ∑ v, (Γ.vertexGenus v : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith [Γ.genus_eq, Γ.vertex_bound]

/-- `R_Γ` 见 `lem:elementary-entry-tests`。 -/
def noiseCount (_Γ : StableGraph g n V E) : ℕ :=
  2 * Fintype.card V + 2 * Fintype.card E

/-- 无标记情形的全局噪声界 `eq:global-noise-bound`。 -/
theorem noiseCount_bound (Γ : StableGraph g 0 V E) :
    (Γ.noiseCount : ℤ) ≤ 10 * g := by
  simp only [noiseCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hv := Γ.vertex_bound
  have he := Γ.edge_bound
  simp only [Nat.cast_zero, add_zero] at hv he
  linarith

/-- 针对任意指定顶点，给出亏格差较小时的第一个界。
无须该顶点的亏格最大。 -/
theorem other_vertices_bound (Γ : StableGraph g 0 V E) (v : V) :
    (Fintype.card V : ℤ) - 1 ≤ 2 * ((g : ℤ) - Γ.vertexGenus v) := by
  let w : V → ℤ := fun u => 2 * (Γ.vertexGenus u : ℤ) - 2 + Γ.valence u
  have hsum : ∑ u, w u = 2 * g - 2 := by simpa [w] using Γ.sum_stability
  have hsplit : (∑ u ∈ Finset.univ.erase v, w u) + w v = ∑ u, w u :=
    Finset.sum_erase_add _ _ (Finset.mem_univ v)
  have hcard : ((Finset.univ.erase v).card : ℤ) + 1 = Fintype.card V := by
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ v)
  have hle : ((Finset.univ.erase v).card : ℤ) ≤ ∑ u ∈ Finset.univ.erase v, w u := by
    calc
      _ = ∑ _u ∈ Finset.univ.erase v, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u _ => by
        have h := Γ.stable u
        change 0 < w u at h
        omega)
  have hval : (0 : ℤ) ≤ Γ.valence v := Nat.cast_nonneg _
  dsimp [w] at hsplit
  linarith

/-- `eq:small-graph-size` 中关于边数的部分。 -/
theorem small_deficit_edge_bound (Γ : StableGraph g 0 V E) (v : V) :
    (Fintype.card E : ℤ) ≤ 3 * ((g : ℤ) - Γ.vertexGenus v) := by
  have hgen : (Γ.vertexGenus v : ℤ) ≤ ∑ u, (Γ.vertexGenus u : ℤ) :=
    Finset.single_le_sum (fun u _ => Nat.cast_nonneg _) (Finset.mem_univ v)
  linarith [Γ.genus_eq, Γ.other_vertices_bound v]

/-- 指定顶点的亏格差较小时的噪声预算。 -/
theorem small_deficit_noise_bound (Γ : StableGraph g 0 V E) (v : V) :
    (Γ.noiseCount : ℤ) ≤ 10 * ((g : ℤ) - Γ.vertexGenus v) + 2 := by
  simp only [noiseCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Γ.other_vertices_bound v, Γ.small_deficit_edge_bound v]

end StableGraph

/-! ## 显式的颜色预算不等式

这里只核验算术关系，未断言存在任何 Chow 理论中的
支撑集推进操作。
-/

namespace ColorBudget

def K : ℕ := 10 ^ 5

def blockSize : ℕ := 2000 * 10 ^ 40

def blockCount : ℕ := 4 * K + 20

/-- 计算 `C_K` 时，无须对 `choose` 的上参数递归。 -/
def C : ℕ := (2 * K).descFactorial 3 / 6

/-- 用相同的下降阶乘公式计算 `D_0`。 -/
def D₀ : ℕ := blockSize.descFactorial 3 / 6

theorem C_eq_choose : C = (2 * K).choose 3 := by
  rw [C, Nat.choose_eq_descFactorial_div_factorial]
  rfl

theorem D₀_eq_choose : D₀ = blockSize.choose 3 := by
  rw [D₀, Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- `10^40` 是在此亏格下 `g^(2/3)` 所需的整数值。 -/
theorem block_scale : (10 ^ 40 : ℕ) ^ 3 = genus ^ 2 := by
  norm_num [genus]

/-- 预留块所需的颜色不到全部颜色的十分之一。 -/
theorem reservation_bound : 10 * (blockCount * blockSize) < genus := by
  norm_num [blockCount, blockSize, K, genus]

/-- 剩余颜色数严格大于 `0.9 g`。 -/
theorem remaining_bound : 9 * genus < 10 * (genus - blockCount * blockSize) := by
  have h := reservation_bound
  omega

theorem C_bound : C < 1334000000000000 := by
  norm_num [C, K, Nat.descFactorial]

theorem block_entry_bound : 10 ^ 9 * genus ^ 2 < D₀ := by
  norm_num [D₀, blockSize, genus, Nat.descFactorial]

theorem ordinary_small_cost : max (10 * K + 3) (C + 1) = C + 1 := by
  norm_num [C, K, Nat.descFactorial]

/-- `eq:small-loss` 中的两个数值不等式，其中第二个不等式
两边同乘 `100`，使计算保持在自然数范围内。 -/
theorem small_loss_bounds :
    3 * genus * (C + 1) + genus * (10 * K + 2) + 2 * K * C < 10 ^ 17 * genus ∧
      100 * (10 ^ 17 * genus) < D₀ := by
  norm_num [C, K, genus, D₀, blockSize, Nat.descFactorial]

/-- 预留块数的界。这里既未假设推进操作存在，
也未从这些数值比较中推出其存在性。 -/
theorem expensive_count_bounds :
    4 * (genus - K - 2) > 3 * genus - 3 ∧ 3 * K + 5 < blockCount := by
  norm_num [genus, K, blockCount]

theorem ordinary_cost_bounds : C + 1 < 11 * genus ∧ 10 * genus + 1 < 11 * genus := by
  norm_num [C, K, genus, Nat.descFactorial]

end ColorBudget

end PixtonChow

end

end OAI

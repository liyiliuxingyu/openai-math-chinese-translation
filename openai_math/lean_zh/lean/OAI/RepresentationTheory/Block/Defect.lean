import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 块、亏群与 Donovan 猜想的阶有界表述

本文件给出若干辅助结果，尚未证明 Donovan 猜想。
块代数取为具体的角环 `b (KG) b = (KG) b`，其单位元为 `b`。
Morita 等价采用 Mathlib 的定义，即由线性函子给出的模范畴等价。

我们证明了固定有限维代数的块数有限、亏群的存在性，
并在假设亏群的阶有界时 Morita 类有限的前提下，
推出亏群固定时 Morita 类有限。我们还证明了在系数域嵌入下
相对应的块具有相同的亏子群。

当有限群可变而亏群的阶有界时，Morita 类的一致有限性
仍未得到证明。这里也未证明块幂等元的下降性和相应映射的双射性、
本原性的保持以及 Morita 等价的标量扩张。
-/
noncomputable section

universe u v w

namespace Donovan

section Blocks

variable {A : Type u} [Ring A]

/-- 块是中心中的非零本原幂等元，
在整个环中未必是本原幂等元。 -/
def IsBlockIdempotent (b : A) : Prop :=
  b ≠ 0 ∧ IsIdempotentElem b ∧ IsMulCentral b ∧
    ∀ e : A, IsIdempotentElem e → IsMulCentral e → e * b = e → e = 0 ∨ e = b

/-- 环中的块幂等元。 -/
def BlockIdempotent (A : Type u) [Ring A] := {b : A // IsBlockIdempotent b}

namespace BlockIdempotent

instance : Coe (BlockIdempotent A) A := ⟨Subtype.val⟩

@[ext] theorem ext {b c : BlockIdempotent A} (h : (b : A) = c) : b = c :=
  Subtype.ext h

theorem ne_zero (b : BlockIdempotent A) : (b : A) ≠ 0 := b.property.1

theorem idempotent (b : BlockIdempotent A) : IsIdempotentElem (b : A) :=
  b.property.2.1

theorem central (b : BlockIdempotent A) : IsMulCentral (b : A) :=
  b.property.2.2.1

theorem primitive (b : BlockIdempotent A) (e : A)
    (he : IsIdempotentElem e) (hc : IsMulCentral e) (heb : e * b = e) :
    e = 0 ∨ e = b :=
  b.property.2.2.2 e he hc heb

/-- 块所对应的环。角环的单位元为 `b`，
一般不同于环境环的单位元。 -/
abbrev Algebra (b : BlockIdempotent A) := b.idempotent.Corner

/-- 对于中心幂等元，角环恰为直和项 `A b`。 -/
theorem mem_corner_iff (b : BlockIdempotent A) (x : A) :
    x ∈ Subsemigroup.corner (b : A) ↔ ∃ a : A, a * b = x :=
  Subsemigroup.mem_corner_iff_mem_range_mul_right b.idempotent b.central

variable (K : Type v) [CommRing K] [_root_.Algebra K A]

/-- 块中的标量形如 `k b`。特别地，单位元为 `b`。 -/
def scalarHom (b : BlockIdempotent A) : K →+* b.Algebra where
  toFun k := ⟨k • (b : A), by
    rw [Subsemigroup.mem_corner_iff b.idempotent]
    constructor
    · rw [mul_smul_comm, b.idempotent.eq]
    · rw [smul_mul_assoc, b.idempotent.eq]⟩
  map_zero' := Subtype.ext (zero_smul K (b : A))
  map_one' := Subtype.ext (one_smul K (b : A))
  map_add' k l := Subtype.ext (add_smul k l (b : A))
  map_mul' k l := Subtype.ext (by
    change (k * l) • (b : A) = (k • (b : A)) * (l • (b : A))
    rw [smul_mul_smul_comm, b.idempotent.eq])

instance algebra (b : BlockIdempotent A) : _root_.Algebra K b.Algebra :=
  (scalarHom K b).toAlgebra' fun k x => Subtype.ext (by
    change (k • (b : A)) * (x.val : A) = (x.val : A) * (k • (b : A))
    rw [smul_mul_assoc, mul_smul_comm,
      ((Subsemigroup.mem_corner_iff b.idempotent).mp x.property).1,
      ((Subsemigroup.mem_corner_iff b.idempotent).mp x.property).2])

/-- 从块到环境代数的包含映射是线性的。由于二者的单位元
可能不同，该映射一般不是保单位元的环同态。 -/
def inclusion (b : BlockIdempotent A) : b.Algebra →ₗ[K] A where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' k x := by
    change (k • (b : A)) * x.val = k • x.val
    rw [smul_mul_assoc, ((Subsemigroup.mem_corner_iff b.idempotent).mp x.property).1]

theorem inclusion_injective (b : BlockIdempotent A) :
    Function.Injective (inclusion K b) := Subtype.val_injective

end BlockIdempotent
end Blocks

section FinitelyManyBlocksOfOneAlgebra

variable {A : Type u} [Ring A]

namespace BlockIdempotent

/-- 不同的本原中心幂等元相互正交。 -/
theorem mul_eq_zero {b c : BlockIdempotent A} (h : b ≠ c) : (b : A) * c = 0 := by
  have he : IsIdempotentElem ((b : A) * c) := by
    change ((b : A) * c) * ((b : A) * c) = (b : A) * c
    calc
      ((b : A) * c) * ((b : A) * c) = (b : A) * ((c : A) * b) * c :=
        by simp only [mul_assoc]
      _ = (b : A) * ((b : A) * c) * c := by rw [(c.central.comm (b : A)).eq]
      _ = ((b : A) * b) * ((c : A) * c) := by simp only [mul_assoc]
      _ = (b : A) * c := by rw [b.idempotent.eq, c.idempotent.eq]
  have hc : IsMulCentral ((b : A) * c) := Set.mul_mem_center b.central c.central
  have hb : ((b : A) * c) * b = (b : A) * c := by
    rw [mul_assoc, (c.central.comm (b : A)).eq, ← mul_assoc, b.idempotent.eq]
  have hc' : ((b : A) * c) * c = (b : A) * c := by
    rw [mul_assoc, c.idempotent.eq]
  obtain hz | hb' := b.primitive _ he hc hb
  · exact hz
  obtain hz | hc'' := c.primitive _ he hc hc'
  · exact hz
  exact (h (ext (hb'.symm.trans hc''))).elim

variable (K : Type v) [Field K] [_root_.Algebra K A]

/-- 本原中心幂等元构成线性无关族。 -/
theorem linearIndependent : LinearIndependent K (fun b : BlockIdempotent A => (b : A)) := by
  classical
  rw [linearIndependent_iff']
  intro s f hs i hi
  have h := congrArg (fun x : A => x * (i : A)) hs
  rw [Finset.sum_mul, zero_mul, Finset.sum_eq_single_of_mem i hi] at h
  · rw [smul_mul_assoc, i.idempotent.eq] at h
    exact (smul_eq_zero.mp h).resolve_right i.ne_zero
  · intro j _ hji
    rw [smul_mul_assoc, mul_eq_zero hji, smul_zero]

/-- 每个给定的有限维代数只有有限多个块。
这一结论并未给出代数可变时 Morita 类型数目的上界。 -/
theorem finite [Module.Finite K A] : Finite (BlockIdempotent A) :=
  (linearIndependent (A := A) K).finite

/-- 赋予块自然的标量作用后，有限维代数的块
本身也是有限维的。 -/
theorem finiteDimensional_corner [Module.Finite K A] (b : BlockIdempotent A) :
    FiniteDimensional K b.Algebra :=
  FiniteDimensional.of_injective (inclusion K b) (inclusion_injective K b)

end BlockIdempotent
end FinitelyManyBlocksOfOneAlgebra

section DefectGroups

variable {K : Type v} [Field K] {G : Type u} [Group G]

/-- 块幂等元在每个群元素的共轭作用下均保持不变。
因此它属于每个真正的 Brauer 映射的定义域。 -/
theorem BlockIdempotent.conjugation_fixed (b : BlockIdempotent (MonoidAlgebra K G))
    (g : G) :
    MonoidAlgebra.single g 1 * (b : MonoidAlgebra K G) *
      MonoidAlgebra.single g⁻¹ 1 = (b : MonoidAlgebra K G) := by
  rw [← (b.central.comm (MonoidAlgebra.single g 1)).eq, mul_assoc,
    MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
    ← MonoidAlgebra.one_def, mul_one]

/-- 将 `D` 的中心化子以外的系数置零。若特征为 `p` 且 `D` 是
`p`-子群，则这一操作在群代数的 `D`-不动子代数上就是 Brauer 映射。
我们只对中心幂等元使用这一操作，并不断言它在整个群代数上保持乘法。 -/
def brauerProjection (D : Subgroup G) (x : MonoidAlgebra K G) :
    MonoidAlgebra K (Subgroup.centralizer (D : Set G)) :=
  MonoidAlgebra.ofCoeff (x.coeff.subtypeDomain
    (fun g => g ∈ Subgroup.centralizer (D : Set G)))

@[simp] theorem brauerProjection_coeff (D : Subgroup G) (x : MonoidAlgebra K G)
    (g : Subgroup.centralizer (D : Set G)) :
    (brauerProjection D x).coeff g = x.coeff g.val := rfl

@[simp] theorem brauerProjection_zero (D : Subgroup G) :
    brauerProjection D (0 : MonoidAlgebra K G) = 0 := rfl

/-- 在使块幂等元的 Brauer 像非零的所有 `p`-子群中，
按包含关系极大的子群即为亏群。此定义不要求亏群可交换。 -/
def IsDefectGroup (p : ℕ) (b : BlockIdempotent (MonoidAlgebra K G))
    (D : Subgroup G) : Prop :=
  Maximal (fun Q : Subgroup G => IsPGroup p Q ∧ brauerProjection Q (b : MonoidAlgebra K G) ≠ 0) D

@[simp] theorem brauerProjection_bot_eq_zero_iff (x : MonoidAlgebra K G) :
    brauerProjection (⊥ : Subgroup G) x = 0 ↔ x = 0 := by
  change MonoidAlgebra.ofCoeff _ = 0 ↔ x = 0
  rw [MonoidAlgebra.ofCoeff_eq_zero, Finsupp.subtypeDomain_eq_zero_iff]
  · exact MonoidAlgebra.coeff_eq_zero
  · intro g _
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have : h = 1 := Subgroup.mem_bot.mp hh
    simp [this]

/-- 每个使 Brauer 像非零的 `p`-子群都包含于某个亏群中。
这里用到了子群偏序集的有限性。 -/
theorem exists_defectGroup_ge [Finite G] (p : ℕ)
    (b : BlockIdempotent (MonoidAlgebra K G)) (Q : Subgroup G)
    (hQ : IsPGroup p Q) (hbQ : brauerProjection Q (b : MonoidAlgebra K G) ≠ 0) :
    ∃ D : Subgroup G, Q ≤ D ∧ IsDefectGroup p b D :=
  ({D : Subgroup G | IsPGroup p D ∧
    brauerProjection D (b : MonoidAlgebra K G) ≠ 0}).toFinite.exists_le_maximal ⟨hQ, hbQ⟩

/-- 依照上述定义，有限群的每个块至少有一个亏群。 -/
theorem exists_defectGroup [Finite G] (p : ℕ)
    (b : BlockIdempotent (MonoidAlgebra K G)) :
    ∃ D : Subgroup G, IsDefectGroup p b D := by
  let s : Set (Subgroup G) :=
    {D | IsPGroup p D ∧ brauerProjection D (b : MonoidAlgebra K G) ≠ 0}
  have hs : s.Nonempty := by
    refine ⟨⊥, IsPGroup.of_bot, ?_⟩
    exact mt (brauerProjection_bot_eq_zero_iff (b : MonoidAlgebra K G)).mp b.ne_zero
  exact s.toFinite.exists_maximal hs

end DefectGroups

section MoritaClasses

/-- 定义在 `K` 上的有限群代数的一个块。群可取遍
指定宇宙内所有有限群类型。 -/
structure FiniteGroupBlock (K : Type v) [Field K] where
  G : Type u
  [group : Group G]
  [finite : Finite G]
  block : BlockIdempotent (MonoidAlgebra K G)

attribute [instance] FiniteGroupBlock.group FiniteGroupBlock.finite

namespace FiniteGroupBlock

variable {K : Type v} [Field K]

/-- 具体的块代数 `KGb`。 -/
abbrev Algebra (B : FiniteGroupBlock.{u, v} K) := B.block.Algebra

/-- 所用的等价关系为线性 Morita 等价，区别于环同构
以及忘却加富结构后的底层范畴等价。 -/
def moritaSetoid (K : Type v) [Field K] : Setoid (FiniteGroupBlock.{u, v} K) where
  r B C := IsMoritaEquivalent K B.Algebra C.Algebra
  iseqv := ⟨fun B => IsMoritaEquivalent.refl K B.Algebra,
    fun h => IsMoritaEquivalent.symm K h, fun h h' => IsMoritaEquivalent.trans K h h'⟩

end FiniteGroupBlock

/-- 固定域 `K` 上所有有限群的块的 Morita 类。 -/
def MoritaClass (K : Type v) [Field K] :=
  Quotient (FiniteGroupBlock.moritaSetoid.{u, v} K)

/-- 以给定块为代表的 Morita 类。 -/
def moritaClass {K : Type v} [Field K] (B : FiniteGroupBlock.{u, v} K) :
    MoritaClass.{u, v} K := Quotient.mk _ B

/-- 该块有一个阶不超过 `M` 的亏群。 -/
def HasDefectAtMost {K : Type v} [Field K] (p M : ℕ) (B : FiniteGroupBlock.{u, v} K) :
    Prop :=
  ∃ D : Subgroup B.G, IsDefectGroup p B.block D ∧ Nat.card D ≤ M

/-- 该块有一个与给定群 `P` 同构的亏群。 -/
def HasDefectIsomorphic {K : Type v} [Field K] (p : ℕ) (P : Type w) [Group P]
    (B : FiniteGroupBlock.{u, v} K) : Prop :=
  ∃ D : Subgroup B.G, IsDefectGroup p B.block D ∧ Nonempty (D ≃* P)

/-- 以亏群的阶不超过 `M` 的块为代表的 Morita 类。 -/
def boundedClasses (p : ℕ) (K : Type v) [Field K] (M : ℕ) :
    Set (MoritaClass.{u, v} K) :=
  moritaClass '' {B | HasDefectAtMost p M B}

/-- 以亏群与 `P` 同构的块为代表的 Morita 类。 -/
def fixedDefectClasses (p : ℕ) (K : Type v) [Field K] (P : Type w) [Group P] :
    Set (MoritaClass.{u, v} K) :=
  moritaClass '' {B | HasDefectIsomorphic p P B}

variable {p : ℕ} {K : Type v} [Field K]

/-- 两个类相等，意味着相应的具体块代数线性 Morita 等价。 -/
theorem moritaClass_eq_iff (B C : FiniteGroupBlock.{u, v} K) :
    moritaClass B = moritaClass C ↔ IsMoritaEquivalent K B.Algebra C.Algebra :=
  Quotient.eq

/-- 亏群的阶为正。 -/
theorem HasDefectAtMost.pos {M : ℕ} {B : FiniteGroupBlock.{u, v} K}
    (h : HasDefectAtMost p M B) : 0 < M := by
  obtain ⟨D, _, hD⟩ := h
  exact lt_of_lt_of_le (Nat.card_pos (α := D)) hD

/-- 对每个块，其亏群的阶都有某个正上界。
因此亏群的定义本身不会使阶有界的类集为空。 -/
theorem exists_positive_defect_bound (p : ℕ) (B : FiniteGroupBlock.{u, v} K) :
    ∃ M : ℕ, 0 < M ∧ HasDefectAtMost p M B := by
  obtain ⟨D, hD⟩ := exists_defectGroup p B.block
  exact ⟨Nat.card D, Nat.card_pos, D, hD, le_rfl⟩

/-- 同构的亏群具有相同的阶。 -/
theorem HasDefectIsomorphic.hasDefectAtMost {P : Type w} [Group P]
    {B : FiniteGroupBlock.{u, v} K} (h : HasDefectIsomorphic p P B) :
    HasDefectAtMost p (Nat.card P) B := by
  obtain ⟨D, hD, ⟨e⟩⟩ := h
  exact ⟨D, hD, (Nat.card_congr e.toEquiv).le⟩

/-- 固定亏群所得的类集是限制亏群阶的上界所得类集的子集。 -/
theorem fixedDefectClasses_subset (p : ℕ) (K : Type v) [Field K]
    (P : Type w) [Group P] :
    fixedDefectClasses.{u, v, w} p K P ⊆ boundedClasses p K (Nat.card P) := by
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨B, hB.hasDefectAtMost, rfl⟩

/-- 固定亏群情形的初等归约。这里将阶有界情形的一致有限性作为假设，
并未证明它。这里也没有对 `P` 作阿贝尔群假设。 -/
theorem finite_fixedDefectClasses_of_bounded
    (h : ∀ M : ℕ, 0 < M → (boundedClasses.{u, v} p K M).Finite)
    (P : Type w) [Group P] [Finite P] :
    (fixedDefectClasses.{u, v, w} p K P).Finite :=
  (h (Nat.card P) Nat.card_pos).subset (fixedDefectClasses_subset p K P)

namespace FiniteGroupBlock

variable {G : Type u} [Group G] [Finite G]

/-- 将某个固定环境群的一个块视为所有有限群的块
所组成的类中的一个元素。 -/
def ofBlock (b : BlockIdempotent (MonoidAlgebra K G)) : FiniteGroupBlock.{u, v} K where
  G := G
  block := b

end FiniteGroupBlock

/-- 对于固定的有限群，其各个块只给出有限多个 Morita 类。
此结论仅涉及固定环境群的情形，尚未证明 Donovan 定理。 -/
theorem finite_classes_for_one_group (K : Type v) [Field K]
    (G : Type u) [Group G] [Finite G] :
    (Set.range (fun b : BlockIdempotent (MonoidAlgebra K G) =>
      moritaClass (FiniteGroupBlock.ofBlock b))).Finite := by
  have : Finite (BlockIdempotent (MonoidAlgebra K G)) := BlockIdempotent.finite K
  exact Set.finite_range _

end MoritaClasses

section CoefficientExtension

variable {K : Type v} [Field K] {L : Type w} [Field L]
variable {G : Type u} [Group G]

/-- 对群环的系数逐一施加域嵌入所得到的映射是单射。 -/
theorem coefficientExtension_injective (f : K →+* L) :
    Function.Injective (MonoidAlgebra.mapRingHom G f) := by
  intro x y h
  apply MonoidAlgebra.ext
  ext g
  apply f.injective
  simpa only [MonoidAlgebra.coeff_mapRingHom] using
    congrArg (fun z : MonoidAlgebra L G => z.coeff g) h

/-- 将中心化子以外的系数置零与施加域嵌入这两个操作
可以交换。这就是 Brauer 映射所需的系数计算。 -/
theorem brauerProjection_coefficientExtension (f : K →+* L) (D : Subgroup G)
    (x : MonoidAlgebra K G) :
    brauerProjection D (MonoidAlgebra.mapRingHom G f x) =
      MonoidAlgebra.mapRingHom (Subgroup.centralizer (D : Set G)) f
        (brauerProjection D x) := by
  apply MonoidAlgebra.ext
  ext g
  simp only [brauerProjection_coeff, MonoidAlgebra.coeff_mapRingHom]

/-- 用于确定亏群的消失判据在系数域嵌入下
保持不变。 -/
theorem brauerProjection_coefficientExtension_eq_zero_iff (f : K →+* L)
    (D : Subgroup G) (x : MonoidAlgebra K G) :
    brauerProjection D (MonoidAlgebra.mapRingHom G f x) = 0 ↔
      brauerProjection D x = 0 := by
  rw [brauerProjection_coefficientExtension]
  constructor
  · intro h
    apply coefficientExtension_injective f
    simpa only [map_zero] using h
  · intro h
    simp only [h, map_zero]

/-- 若两个具体的块幂等元通过系数扩张相对应，
则它们的亏子群完全相同。本引理并未断言
每个块都可以下降，也未断言本原性得以保持。 -/
theorem isDefectGroup_coefficientExtension_iff (f : K →+* L) (p : ℕ)
    (b : BlockIdempotent (MonoidAlgebra K G))
    (c : BlockIdempotent (MonoidAlgebra L G))
    (h : MonoidAlgebra.mapRingHom G f (b : MonoidAlgebra K G) = (c : MonoidAlgebra L G))
    (D : Subgroup G) : IsDefectGroup p c D ↔ IsDefectGroup p b D := by
  unfold IsDefectGroup Maximal
  simp only [← h, ne_eq, brauerProjection_coefficientExtension_eq_zero_iff]

end CoefficientExtension

end Donovan

end

end OAI

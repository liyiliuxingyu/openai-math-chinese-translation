import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

open scoped BigOperators
open Finset

namespace ForestSpace

attribute [local instance] Classical.propDecidable

section ModulusDefinitions

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 余维有限的闭子空间。 -/
def Cofinite : Type :=
  {F : Submodule ℝ E // IsClosed (F : Set E) ∧ FiniteDimensional ℝ (E ⧸ F)}

/-- 内层的单侧超出量及其下确界。 -/
def aucValues (N : E → ℝ) (t : ℝ) (x : E) (F : Cofinite E) : Set ℝ :=
  {a | ∃ y : E, y ∈ F.val ∧ N y = 1 ∧ a = N (x + t • y) - 1}

noncomputable def aucInner (N : E → ℝ) (t : ℝ) (x : E) (F : Cofinite E) : ℝ :=
  sInf (aucValues E N t x F)

noncomputable def aucCenter (N : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  sSup (Set.range (aucInner E N t x))

/-- 单侧渐近一致凸性模，依次按下确界、
上确界、下确界的顺序取值。 -/
noncomputable def aucModulus (N : E → ℝ) (t : ℝ) : ℝ :=
  sInf {a | ∃ x : E, N x = 1 ∧ a = aucCenter E N t x}

/-- 内层对正负两个方向的超出量取平均，不将其替换为最大值。 -/
def averageValues (N : E → ℝ) (t : ℝ) (x : E) (F : Cofinite E) : Set ℝ :=
  {a | ∃ y : E, y ∈ F.val ∧ N y = 1 ∧
    a = (N (x+t•y) + N (x-t•y))/((2 : ℕ) : ℝ) - 1}

noncomputable def averageInner (N : E → ℝ) (t : ℝ) (x : E) (F : Cofinite E) : ℝ :=
  sInf (averageValues E N t x F)

noncomputable def averageCenter (N : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  sSup (Set.range (averageInner E N t x))

/-- 平均渐近中点模。 -/
noncomputable def averageModulus (N : E → ℝ) (t : ℝ) : ℝ :=
  sInf {a | ∃ x : E, N x = 1 ∧ a = averageCenter E N t x}

end ModulusDefinitions

/-- 用给定的实半范数原样表示等价范数，并显式给出正的
比较常数。下界不等式保证它是范数。 -/
structure EquivalentNorm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : ℝ) where
  N : Seminorm ℝ E
  alpha_pos : 0 < α
  alpha_le_beta : α ≤ β
  lower : ∀ x : E, α*‖x‖ ≤ N x
  upper : ∀ x : E, N x ≤ β*‖x‖

/-- 通过典范映射表述的自反性，不仅仅是抽象同构。 -/
def Reflexive (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)

/-- AUC 要求每个严格为正的参数都对应严格为正的模值。 -/
def IsAUC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : E → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → 0 < aucModulus E N t

/-- 有限的序凸链。空链只给出零检验，不影响结果。 -/
def IsSegment {V : Type} [PartialOrder V] (S : Finset V) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)

/-- 一个区段上的坐标之和。 -/
def segSum {V : Type} (u : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, u v

/-- 对每族互不相交的区段检验给出的平方界。 -/
def TestBound {V : Type} [PartialOrder V] (u : V → ℝ) (C : ℝ) : Prop :=
  ∀ (ι : Type) (_ : Fintype ι) (S : ι → Finset V),
    (∀ i, IsSegment (S i)) → Pairwise (fun i j => Disjoint (S i) (S j)) →
    ∑ i, segSum u (S i) ^ 2 ≤ C

section SegmentNorm

variable {V : Type} [PartialOrder V]

/-- 所有互不相交的区段的平方检验。对有限指标类型作全称量化
等价于考虑族 S₁,...,Sₘ。空族
只给检验值集合加入零。 -/
def testValues (u : V → ℝ) : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (S : ι → Finset V),
    (∀ i, IsSegment (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    r = ∑ i, segSum u (S i) ^ 2}

noncomputable def squareSup (u : V → ℝ) : ℝ := sSup (testValues u)

/-- 恰为互不相交区段范数，写成各平方检验值的
上确界的平方根。 -/
noncomputable def rho (u : V → ℝ) : ℝ := Real.sqrt (squareSup u)

noncomputable def l1size (u : V →₀ ℝ) : ℝ := ∑ v ∈ u.support, |u v|

end SegmentNorm

/-- 有限支撑坐标向量上的互不相交区段半范数。 -/
def segmentSeminorm (V : Type) [PartialOrder V] : Seminorm ℝ (V →₀ ℝ) := by
  have segSum_zero [PartialOrder V] (S : Finset V) : segSum (0 : V → ℝ) S = 0 := by
    simp [segSum]
  have segSum_add [PartialOrder V] (u v : V → ℝ) (S : Finset V) :
      segSum (u + v) S = segSum u S + segSum v S := by
    simp [segSum, Finset.sum_add_distrib]
  have segSum_smul [PartialOrder V] (a : ℝ) (u : V → ℝ) (S : Finset V) :
      segSum (a • u) S = a * segSum u S := by
    simp [segSum, Finset.mul_sum]
  have TestBound.nonneg {u : V → ℝ} {C : ℝ} (h : TestBound u C) : 0 ≤ C := by
    simpa using h PEmpty inferInstance PEmpty.elim (by simp) (by simp [Pairwise])
  have TestBound.zero : TestBound (0 : V → ℝ) 0 := by
    intro ι inst S hS hd
    simp [segSum]
  have TestBound.smul {u : V → ℝ} {C : ℝ} (h : TestBound u C) (a : ℝ) :
      TestBound (a • u) (a ^ 2 * C) := by
    intro ι inst S hS hd
    have hh := mul_le_mul_of_nonneg_left (h ι inst S hS hd) (sq_nonneg a)
    simpa only [segSum_smul, mul_pow, Finset.mul_sum] using hh
  have TestBound.add {u v : V → ℝ} {A B : ℝ}
      (hu : TestBound u (A ^ 2)) (hv : TestBound v (B ^ 2))
      (hA : 0 ≤ A) (hB : 0 ≤ B) : TestBound (u + v) ((A + B) ^ 2) := by
    intro ι inst S hS hd
    have h₁ := hu ι inst S hS hd
    have h₂ := hv ι inst S hS hd
    have hc := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset ι)
      (fun i => segSum u (S i)) (fun i => segSum v (S i))
    have hs₁ : Real.sqrt (∑ i, segSum u (S i) ^ 2) ≤ A :=
      (Real.sqrt_le_iff).2 ⟨hA, h₁⟩
    have hs₂ : Real.sqrt (∑ i, segSum v (S i) ^ 2) ≤ B :=
      (Real.sqrt_le_iff).2 ⟨hB, h₂⟩
    have hc' : ∑ i, segSum u (S i) * segSum v (S i) ≤ A * B :=
      hc.trans (mul_le_mul hs₁ hs₂ (Real.sqrt_nonneg _) hA)
    have he : (∑ i, segSum (u + v) (S i) ^ 2) =
        (∑ i, segSum u (S i) ^ 2) + 2 * (∑ i, segSum u (S i) * segSum v (S i)) +
        (∑ i, segSum v (S i) ^ 2) := by
      simp only [segSum_add, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [he]
    nlinarith
  have zero_mem_testValues (u : V → ℝ) : 0 ∈ testValues u := by
    refine ⟨PEmpty, inferInstance, PEmpty.elim, by simp, by simp [Pairwise], ?_⟩
    simp [segSum]
  have TestBound.bddAbove {u : V → ℝ} {C : ℝ} (h : TestBound u C) :
      BddAbove (testValues u) := by
    refine ⟨C, ?_⟩
    rintro r ⟨ι, inst, S, hs, hd, rfl⟩
    exact h ι inst S hs hd
  have TestBound.squareSup_le {u : V → ℝ} {C : ℝ} (h : TestBound u C) :
      squareSup u ≤ C := by
    apply csSup_le ⟨0, zero_mem_testValues u⟩
    rintro r ⟨ι, inst, S, hs, hd, rfl⟩
    exact h ι inst S hs hd
  have testBound_squareSup {u : V → ℝ} (hu : ∃ C, TestBound u C) :
      TestBound u (squareSup u) := by
    intro ι inst S hs hd
    exact le_csSup (TestBound.bddAbove hu.choose_spec) ⟨ι, inst, S, hs, hd, rfl⟩
  have squareSup_nonneg {u : V → ℝ} (hu : ∃ C, TestBound u C) : 0 ≤ squareSup u :=
    TestBound.nonneg (testBound_squareSup hu)
  have rho_nonneg (u : V → ℝ) : 0 ≤ rho u := Real.sqrt_nonneg _
  have rho_sq {u : V → ℝ} (hu : ∃ C, TestBound u C) : rho u ^ 2 = squareSup u :=
    Real.sq_sqrt (squareSup_nonneg hu)
  have testBound_rho_sq {u : V → ℝ} (hu : ∃ C, TestBound u C) : TestBound u (rho u ^ 2) := by
    rw [rho_sq hu]
    exact testBound_squareSup hu
  have rho_le_of_testBound {u : V → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (hu : TestBound u (C ^ 2)) : rho u ≤ C :=
    Real.sqrt_le_iff.mpr ⟨hC, TestBound.squareSup_le hu⟩
  have rho_add_le {u v : V → ℝ} (hu : ∃ C, TestBound u C) (hv : ∃ C, TestBound v C) :
      rho (u + v) ≤ rho u + rho v :=
    rho_le_of_testBound (add_nonneg (rho_nonneg u) (rho_nonneg v))
      (TestBound.add (testBound_rho_sq hu) (testBound_rho_sq hv) (rho_nonneg u) (rho_nonneg v))
  have rho_smul_le {u : V → ℝ} (hu : ∃ C, TestBound u C) (a : ℝ) :
      rho (a • u) ≤ |a| * rho u := by
    apply rho_le_of_testBound (mul_nonneg (abs_nonneg a) (rho_nonneg u))
    have hh := TestBound.smul (testBound_rho_sq hu) a
    simpa only [mul_pow, sq_abs] using hh
  have rho_zero : rho (0 : V → ℝ) = 0 := by
    apply le_antisymm _ (rho_nonneg _)
    apply rho_le_of_testBound (C := 0) (by norm_num)
    simpa using (TestBound.zero : TestBound (0 : V → ℝ) 0)
  have l1size_nonneg [PartialOrder V] (u : V →₀ ℝ) : 0 ≤ l1size u :=
    sum_nonneg (fun vertex _ => abs_nonneg (u vertex))
  have finset_abs_sum_le_l1size [PartialOrder V] (u : V →₀ ℝ) (S : Finset V) :
      ∑ v ∈ S, |u v| ≤ l1size u := by
    have he : (∑ v ∈ S ∪ u.support, |u v|) = l1size u := by
      symm
      apply sum_subset subset_union_right
      intro v hv hn
      rw [Finsupp.notMem_support_iff.mp hn, abs_zero]
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun v hv hn => abs_nonneg _)
  have testBound_l1size (u : V →₀ ℝ) : TestBound u (l1size u ^ 2) := by
    intro ι inst S hS hd
    have habs : (∑ i, |segSum u (S i)|) ≤ l1size u := by
      calc
        (∑ i, |segSum u (S i)|) ≤ ∑ i, ∑ v ∈ S i, |u v| :=
          sum_le_sum fun i hi => abs_sum_le_sum_abs _ _
        _ = ∑ v ∈ univ.biUnion S, |u v| :=
          (sum_biUnion (by intro i hi j hj hij; exact hd hij)).symm
        _ ≤ l1size u := finset_abs_sum_le_l1size u _
    have hsq := sum_sq_le_sq_sum_of_nonneg
      (s := (univ : Finset ι)) (f := fun i => |segSum u (S i)|) (fun i hi => abs_nonneg _)
    simp only [sq_abs] at hsq
    have hnonneg : 0 ≤ ∑ i, |segSum u (S i)| := sum_nonneg (fun i hi => abs_nonneg _)
    nlinarith [l1size_nonneg u]
  have finsupp_has_testBound (u : V →₀ ℝ) : ∃ C, TestBound u C := ⟨_, testBound_l1size u⟩
  exact Seminorm.ofSMulLE (fun u : V →₀ ℝ => rho u) rho_zero
    (fun u v => rho_add_le (finsupp_has_testBound u) (finsupp_has_testBound v))
    (fun a u => by simpa only [Real.norm_eq_abs, Finsupp.coe_smul] using rho_smul_le (finsupp_has_testBound u) a)

/-- 配备区段范数的有限支撑坐标向量（用类型别名避免
与有限支撑函数上的其他范数发生冲突）。 -/
def TestVector (V : Type) := V →₀ ℝ

namespace TestVector

variable {V : Type}

instance : AddCommGroup (TestVector V) := inferInstanceAs (AddCommGroup (V →₀ ℝ))

instance : Module ℝ (TestVector V) := inferInstanceAs (Module ℝ (V →₀ ℝ))

def toFinsupp (u : TestVector V) : V →₀ ℝ := u

instance : CoeFun (TestVector V) (fun _ => V → ℝ) := ⟨fun u => u.toFinsupp⟩

variable [PartialOrder V]

instance : Norm (TestVector V) := ⟨fun u => rho u⟩

instance : NormedAddCommGroup (TestVector V) := by
  have isSegment_singleton (v : V) : IsSegment ({v} : Finset V) := by
    constructor
    · intro a ha b hb
      simp only [mem_singleton] at ha hb
      subst a
      subst b
      exact Or.inl le_rfl
    · intro a ha b hb c hac hcb
      simp only [mem_singleton] at ha hb ⊢
      subst a
      subst b
      exact le_antisymm hcb hac
  have TestBound.nonneg {u : V → ℝ} {C : ℝ} (h : TestBound u C) : 0 ≤ C := by
    simpa using h PEmpty inferInstance PEmpty.elim (by simp) (by simp [Pairwise])
  have TestBound.single {u : V → ℝ} {C : ℝ} (h : TestBound u C)
      {S : Finset V} (hS : IsSegment S) : segSum u S ^ 2 ≤ C := by
    simpa using h Unit inferInstance (fun _ => S) (fun _ => hS)
      (by simp [Pairwise])
  have TestBound.bddAbove {u : V → ℝ} {C : ℝ} (h : TestBound u C) :
      BddAbove (testValues u) := by
    refine ⟨C, ?_⟩
    rintro r ⟨ι, inst, S, hs, hd, rfl⟩
    exact h ι inst S hs hd
  have testBound_squareSup {u : V → ℝ} (hu : ∃ C, TestBound u C) :
      TestBound u (squareSup u) := by
    intro ι inst S hs hd
    exact le_csSup (TestBound.bddAbove hu.choose_spec) ⟨ι, inst, S, hs, hd, rfl⟩
  have squareSup_nonneg {u : V → ℝ} (hu : ∃ C, TestBound u C) : 0 ≤ squareSup u :=
    TestBound.nonneg (testBound_squareSup hu)
  have rho_nonneg (u : V → ℝ) : 0 ≤ rho u := Real.sqrt_nonneg _
  have rho_sq {u : V → ℝ} (hu : ∃ C, TestBound u C) : rho u ^ 2 = squareSup u :=
    Real.sq_sqrt (squareSup_nonneg hu)
  have testBound_rho_sq {u : V → ℝ} (hu : ∃ C, TestBound u C) : TestBound u (rho u ^ 2) := by
    rw [rho_sq hu]
    exact testBound_squareSup hu
  have coordinate_le_rho {u : V → ℝ} (hu : ∃ C, TestBound u C) (v : V) :
      |u v| ≤ rho u := by
    have hh := TestBound.single (testBound_rho_sq hu) (isSegment_singleton v)
    simp only [segSum, sum_singleton] at hh
    exact (sq_le_sq₀ (abs_nonneg _) (rho_nonneg _)).mp (by simpa only [sq_abs] using hh)
  have l1size_nonneg [PartialOrder V] (u : V →₀ ℝ) : 0 ≤ l1size u :=
    sum_nonneg (fun vertex _ => abs_nonneg (u vertex))
  have finset_abs_sum_le_l1size [PartialOrder V] (u : V →₀ ℝ) (S : Finset V) :
      ∑ v ∈ S, |u v| ≤ l1size u := by
    have he : (∑ v ∈ S ∪ u.support, |u v|) = l1size u := by
      symm
      apply sum_subset subset_union_right
      intro v hv hn
      rw [Finsupp.notMem_support_iff.mp hn, abs_zero]
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun v hv hn => abs_nonneg _)
  have testBound_l1size (u : V →₀ ℝ) : TestBound u (l1size u ^ 2) := by
    intro ι inst S hS hd
    have habs : (∑ i, |segSum u (S i)|) ≤ l1size u := by
      calc
        (∑ i, |segSum u (S i)|) ≤ ∑ i, ∑ v ∈ S i, |u v| :=
          sum_le_sum fun i hi => abs_sum_le_sum_abs _ _
        _ = ∑ v ∈ univ.biUnion S, |u v| :=
          (sum_biUnion (by intro i hi j hj hij; exact hd hij)).symm
        _ ≤ l1size u := finset_abs_sum_le_l1size u _
    have hsq := sum_sq_le_sq_sum_of_nonneg
      (s := (univ : Finset ι)) (f := fun i => |segSum u (S i)|) (fun i hi => abs_nonneg _)
    simp only [sq_abs] at hsq
    have hnonneg : 0 ≤ ∑ i, |segSum u (S i)| := sum_nonneg (fun i hi => abs_nonneg _)
    nlinarith [l1size_nonneg u]
  have finsupp_has_testBound (u : V →₀ ℝ) : ∃ C, TestBound u C := ⟨_, testBound_l1size u⟩
  exact NormedAddCommGroup.ofCore (𝕜 := ℝ) {
    norm_nonneg u := apply_nonneg (segmentSeminorm V) u.toFinsupp
    norm_triangle u v := map_add_le_add (segmentSeminorm V) u.toFinsupp v.toFinsupp
    norm_smul a u := map_smul_eq_mul (segmentSeminorm V) a u.toFinsupp
    norm_eq_zero_iff u := ⟨by
      intro h
      apply Finsupp.ext
      intro v
      have hh := coordinate_le_rho (finsupp_has_testBound u.toFinsupp) v
      change rho u.toFinsupp = 0 at h
      rw [h] at hh
      exact abs_nonpos_iff.mp hh, by
      rintro rfl
      exact map_zero (segmentSeminorm V)⟩ }

instance : NormedSpace ℝ (TestVector V) where
  norm_smul_le a u := le_of_eq (map_smul_eq_mul (segmentSeminorm V) a u.toFinsupp)

end TestVector

/-- J(T)，即有限支撑向量关于互不相交区段范数的完备化。 -/
abbrev J (V : Type) [PartialOrder V] := UniformSpace.Completion (TestVector V)

/-- 完整的连续对偶空间，用于有限高度森林的例子。 -/
abbrev FullDual (V : Type) [PartialOrder V] := StrongDual ℝ (J V)

section CoordinateCompletion

variable {W : no_index Type} [PartialOrder W]

instance fullDualAddCommGroup : AddCommGroup (FullDual W) :=
  inferInstanceAs (AddCommGroup (StrongDual ℝ (J W)))

end CoordinateCompletion

/-- 按延拓关系排序的有限字，包含作为根的空字。 -/
structure Word where
  letters : List ℕ
  deriving DecidableEq

namespace Word

instance : PartialOrder Word where
  le a b := a.letters <+: b.letters
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm a b hab hba := by
    have h := hab.eq_of_length (Nat.le_antisymm hab.length_le hba.length_le)
    cases a; cases b; cases h; rfl

end Word

/-- 一片不交森林，对每个 `h≥1` 取一份 `Nat^{≤h}`。 -/
structure Vertex where
  height : ℕ
  positive : 1 ≤ height
  word : Word
  bounded : word.letters.length ≤ height
  deriving DecidableEq

namespace Vertex

instance : PartialOrder Vertex where
  le a b := a.height = b.height ∧ a.word ≤ b.word
  le_refl _ := ⟨rfl,le_rfl⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1,hab.2.trans hbc.2⟩
  le_antisymm a b hab hba := by
    obtain ⟨hh, hw⟩ := hab
    have he := le_antisymm hw hba.2
    cases a; cases b; cases hh; cases he; rfl

end Vertex

namespace Diamond

/-- 给边指定方向并枚举。计算距离时仅使用相应的
边长为一的无向简单图。 -/
structure Network where
  V : Type
  E : Type
  left : E → V
  right : E → V
  distinct : ∀ e, left e ≠ right e

namespace Network

variable (A : Network)

def graph : SimpleGraph A.V where
  Adj u v := ∃ e : A.E, (A.left e = u ∧ A.right e = v) ∨
    (A.right e = u ∧ A.left e = v)
  symm := ⟨by
    rintro u v ⟨e,h | h⟩
    · exact ⟨e,Or.inr ⟨h.2,h.1⟩⟩
    · exact ⟨e,Or.inl ⟨h.2,h.1⟩⟩⟩
  loopless := ⟨by
    rintro u ⟨e,h | h⟩
    · exact A.distinct e (h.1.trans h.2.symm)
    · exact A.distinct e (h.2.trans h.1.symm)⟩

/-- 将每条边替换为可数无穷多条内部互不相交、各含两条边的
路径。保留所有原顶点，每一对 (edge,index) 给出一个新中点。 -/
@[reducible] def refine : Network where
  V := Sum A.V (A.E × ℕ)
  E := A.E × ℕ × Bool
  left e := if e.2.2 then Sum.inr (e.1,e.2.1) else Sum.inl (A.left e.1)
  right e := if e.2.2 then Sum.inl (A.right e.1) else Sum.inr (e.1,e.2.1)
  distinct := by rintro ⟨e,j,b⟩; cases b <;> simp

/-- 从任意网络出发，反复进行完全相同的边替换。
此递归先作第一次替换，再处理其余各次替换。 -/
@[reducible] def iterate : Network → ℕ → Network
  | A,0 => A
  | A,n+1 => iterate A.refine n

end Network

/-- D₀ 恰由一条边构成。 -/
@[reducible] def base : Network where
  V := Bool
  E := Unit
  left _ := false
  right _ := true
  distinct _ := by decide

/-- 可数分支的菱形图，当前各边的长度均为一。 -/
@[reducible] def diamond (k : ℕ) := base.iterate k

/-- 最短路径距离，直接采用 Mathlib 的图距离。 -/
def distance (k : ℕ) (u v : (diamond k).V) : ℝ := ((diamond k).graph.dist u v : ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 畸变的约定，含任意正比例因子。 -/
def EmbeddingBound (k : ℕ) (f : (diamond k).V → E) (C : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ u v,
    s*distance k u v ≤ ‖f u-f v‖ ∧ ‖f u-f v‖ ≤ C*s*distance k u v

end Diamond

/-- 这里的空间
是对指定区段范数作完备化后所得空间的整个连续对偶空间，
不能用坐标完备化来代替该对偶空间。 -/
theorem main_theorem :
    (¬FiniteDimensional ℝ (FullDual Vertex)) ∧
    TopologicalSpace.SeparableSpace (FullDual Vertex) ∧
    Reflexive (FullDual Vertex) ∧
    (∀ (α β : ℝ) (R : EquivalentNorm (FullDual Vertex) α β), ¬IsAUC R.N) ∧
    (∀ t : ℝ, 0 < t →
      Real.sqrt (1+t^2/12)-1 ≤ averageModulus (FullDual Vertex) norm t) ∧
    (∀ (k : ℕ) (f : (Diamond.diamond k).V → FullDual Vertex) (C : ℝ),
      Diamond.EmbeddingBound k f C → Real.sqrt (1+(k:ℝ)/12) ≤ C) := by
  sorry

end ForestSpace

end

end OAI

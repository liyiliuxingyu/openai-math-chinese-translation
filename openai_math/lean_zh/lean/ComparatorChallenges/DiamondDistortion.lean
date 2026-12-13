import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

universe u v


open scoped BigOperators Classical Topology
open Set

namespace DiamondDistortion

structure SegmentSystem (ι : Type*) where
  IsSegment : Finset ι → Prop
  singleton : ∀ v, IsSegment {v}

namespace SegmentSystem

variable {ι : Type*} (T : SegmentSystem ι)

/-- 原空间的线段范数定义中所表示的两两不交的线段族。 -/
structure Family where
  n : ℕ
  seg : Fin n → Finset ι
  allowed : ∀ i, T.IsSegment (seg i)
  disjoint : Pairwise (fun i j => Disjoint (seg i) (seg j))

instance : Nonempty T.Family := ⟨{
  n := 0
  seg := Fin.elim0
  allowed := fun i => Fin.elim0 i
  disjoint := fun {i} => Fin.elim0 i }⟩

variable {T}

/-- 将线段检验表示成取值于欧氏空间的线性映射。 -/
def Family.test (F : T.Family) : (ι →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin F.n) where
  toFun u := WithLp.toLp 2 (fun i => ∑ v ∈ F.seg i, u v)
  map_add' u v := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' c u := by
    ext i
    simp [Finset.mul_sum]

def Family.seminorm (F : T.Family) : Seminorm ℝ (ι →₀ ℝ) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin F.n))).comp F.test

variable (T)

def primalSeminorm : Seminorm ℝ (ι →₀ ℝ) := ⨆ F : T.Family, F.seminorm

/-- 由单点线段构成的族保证线段半范数能够分离不同的点。 -/
def singletonFamily (v : ι) : T.Family where
  n := 1
  seg _ := {v}
  allowed _ := T.singleton v
  disjoint := by intro i j h; exact False.elim (h (Subsingleton.elim _ _))

def Primal (_T : SegmentSystem ι) := ι →₀ ℝ

instance : AddCommGroup T.Primal := inferInstanceAs (AddCommGroup (ι →₀ ℝ))
instance : Module ℝ T.Primal := inferInstanceAs (Module ℝ (ι →₀ ℝ))

instance : NormedAddCommGroup T.Primal := by
  have Family.test_apply (F : T.Family) (u : ι →₀ ℝ) (i : Fin F.n) :
      F.test u i = ∑ v ∈ F.seg i, u v := rfl
  have Family.seminorm_apply (F : T.Family) (u : ι →₀ ℝ) :
      F.seminorm u = ‖F.test u‖ := rfl
  have Family.test_single_le (F : T.Family) (v : ι) (r : ℝ) :
      ‖F.test (Finsupp.single v r)‖ ≤ |r| := by
    classical
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_left (abs_nonneg r)).2
    by_cases h : ∃ i, v ∈ F.seg i
    · obtain ⟨i, hi⟩ := h
      have hne : ∀ j, j ≠ i → v ∉ F.seg j := by
        intro j hji hj
        exact Finset.disjoint_left.mp (F.disjoint hji) hj hi
      rw [Finset.sum_eq_single i]
      · simp [Family.test, Finsupp.single_apply, hi]
      · intro j _ hji
        simp [Family.test, Finsupp.single_apply, hne j hji]
      · simp
    · have hn : ∀ i, v ∉ F.seg i := by simpa using h
      simp [Family.test, Finsupp.single_apply, hn, sq_nonneg]
  have Family.test_le_l1 (F : T.Family) (u : ι →₀ ℝ) :
      ‖F.test u‖ ≤ u.sum (fun _ r => |r|) := by
    classical
    calc
      ‖F.test u‖ = ‖∑ v ∈ u.support, F.test (Finsupp.single v (u v))‖ := by
        rw [← map_sum]
        congr 2
        exact (Finsupp.sum_single u).symm
      _ ≤ ∑ v ∈ u.support, ‖F.test (Finsupp.single v (u v))‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ u.support, |u v| := Finset.sum_le_sum fun v _ => Family.test_single_le F v (u v)
      _ = u.sum (fun _ r => |r|) := rfl
  have families_bddAbove : BddAbove (Set.range (Family.seminorm (T := T))) := by
    rw [Seminorm.bddAbove_range_iff]
    intro u
    exact ⟨u.sum (fun _ r => |r|), by rintro _ ⟨F, rfl⟩; exact Family.test_le_l1 F u⟩
  have test_le_primal (F : T.Family) (u : ι →₀ ℝ) :
      ‖F.test u‖ ≤ T.primalSeminorm u := by
    rw [primalSeminorm, Seminorm.iSup_apply families_bddAbove]
    exact le_ciSup (⟨u.sum (fun _ r => |r|), by
      rintro _ ⟨G, rfl⟩; exact Family.test_le_l1 G u⟩ :
      BddAbove (Set.range (fun G : T.Family => G.seminorm u))) F
  have coordinate_le_primal (u : ι →₀ ℝ) (v : ι) : |u v| ≤ T.primalSeminorm u := by
    have h := test_le_primal (T.singletonFamily v) u
    rw [EuclideanSpace.norm_eq] at h
    change Real.sqrt (∑ _ : Fin 1, ‖∑ w ∈ ({v} : Finset ι), u w‖ ^ 2) ≤ _ at h
    simpa [Real.sqrt_sq_eq_abs] using h
  have primal_eq_zero_iff (u : ι →₀ ℝ) : T.primalSeminorm u = 0 ↔ u = 0 := by
    constructor
    · intro h
      ext v
      have := coordinate_le_primal u v
      simpa [h] using this
    · rintro rfl
      exact map_zero _
  exact AddGroupNorm.toNormedAddCommGroup
    { T.primalSeminorm.toAddGroupSeminorm with
      eq_zero_of_map_eq_zero' := fun u h => (primal_eq_zero_iff u).mp h }

instance : NormedSpace ℝ T.Primal where
  norm_smul_le c u := le_of_eq (T.primalSeminorm.smul' c u)

abbrev JamesSpace := UniformSpace.Completion T.Primal

/-- 该空间的全体实连续线性泛函组成的对偶空间。 -/
abbrev Dual := StrongDual ℝ T.JamesSpace

/-- 有限数组上的坐标求值，由单点检验给出上界。 -/
def coordinateFinite (v : ι) : T.Primal →L[ℝ] ℝ := by
  have Family.test_apply (F : T.Family) (u : ι →₀ ℝ) (i : Fin F.n) :
      F.test u i = ∑ v ∈ F.seg i, u v := rfl
  have Family.seminorm_apply (F : T.Family) (u : ι →₀ ℝ) :
      F.seminorm u = ‖F.test u‖ := rfl
  have Family.test_single_le (F : T.Family) (v : ι) (r : ℝ) :
      ‖F.test (Finsupp.single v r)‖ ≤ |r| := by
    classical
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_left (abs_nonneg r)).2
    by_cases h : ∃ i, v ∈ F.seg i
    · obtain ⟨i, hi⟩ := h
      have hne : ∀ j, j ≠ i → v ∉ F.seg j := by
        intro j hji hj
        exact Finset.disjoint_left.mp (F.disjoint hji) hj hi
      rw [Finset.sum_eq_single i]
      · simp [Family.test, Finsupp.single_apply, hi]
      · intro j _ hji
        simp [Family.test, Finsupp.single_apply, hne j hji]
      · simp
    · have hn : ∀ i, v ∉ F.seg i := by simpa using h
      simp [Family.test, Finsupp.single_apply, hn, sq_nonneg]
  have Family.test_le_l1 (F : T.Family) (u : ι →₀ ℝ) :
      ‖F.test u‖ ≤ u.sum (fun _ r => |r|) := by
    classical
    calc
      ‖F.test u‖ = ‖∑ v ∈ u.support, F.test (Finsupp.single v (u v))‖ := by
        rw [← map_sum]
        congr 2
        exact (Finsupp.sum_single u).symm
      _ ≤ ∑ v ∈ u.support, ‖F.test (Finsupp.single v (u v))‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ u.support, |u v| := Finset.sum_le_sum fun v _ => Family.test_single_le F v (u v)
      _ = u.sum (fun _ r => |r|) := rfl
  have families_bddAbove : BddAbove (Set.range (Family.seminorm (T := T))) := by
    rw [Seminorm.bddAbove_range_iff]
    intro u
    exact ⟨u.sum (fun _ r => |r|), by rintro _ ⟨F, rfl⟩; exact Family.test_le_l1 F u⟩
  have test_le_primal (F : T.Family) (u : ι →₀ ℝ) :
      ‖F.test u‖ ≤ T.primalSeminorm u := by
    rw [primalSeminorm, Seminorm.iSup_apply families_bddAbove]
    exact le_ciSup (⟨u.sum (fun _ r => |r|), by
      rintro _ ⟨G, rfl⟩; exact Family.test_le_l1 G u⟩ :
      BddAbove (Set.range (fun G : T.Family => G.seminorm u))) F
  have coordinate_le_primal (u : ι →₀ ℝ) (v : ι) : |u v| ≤ T.primalSeminorm u := by
    have h := test_le_primal (T.singletonFamily v) u
    rw [EuclideanSpace.norm_eq] at h
    change Real.sqrt (∑ _ : Fin 1, ‖∑ w ∈ ({v} : Finset ι), u w‖ ^ 2) ≤ _ at h
    simpa [Real.sqrt_sq_eq_abs] using h
  exact (show T.Primal →ₗ[ℝ] ℝ from Finsupp.lapply v).mkContinuous 1 (by
      intro u
      change ‖(show ι →₀ ℝ from u) v‖ ≤ 1 * T.primalSeminorm u
      simpa only [one_mul, Real.norm_eq_abs] using coordinate_le_primal u v)

def coordinate (v : ι) : T.Dual :=
  (T.coordinateFinite v).extend UniformSpace.Completion.toComplL

/-- 原空间中的单位坐标向量及其在完备化中的典范像。 -/
def unitFinite (v : ι) : T.Primal := Finsupp.single v 1

def unitVector (v : ι) : T.JamesSpace := (T.unitFinite v : T.JamesSpace)

def headDual (H : Finset ι) : T.Dual →L[ℝ] T.Dual :=
  ∑ v ∈ H, (ContinuousLinearMap.apply ℝ ℝ (T.unitVector v)).smulRight (T.coordinate v)

/-- 坐标泛函张成的子空间的范数闭包。这里只取这一闭包，不取无穷树的整个对偶空间。 -/
def CoordinatePredual : Submodule ℝ T.Dual :=
  (Submodule.span ℝ (Set.range T.coordinate)).topologicalClosure

end SegmentSystem

/-- 祖先序中的一个有限区间。这样可使每棵树都保留根。 -/
def intervalSystem {ι : Type*} (r : ι → ι → Prop)
    (hrefl : ∀ a, r a a) (hanti : ∀ a b, r a b → r b a → a = b) : SegmentSystem ι where
  IsSegment s := ∃ a b, r a b ∧ ∀ v, v ∈ s ↔ r a v ∧ r v b
  singleton v := by
    refine ⟨v, v, hrefl v, ?_⟩
    intro w
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hrefl _, hrefl _⟩
    · intro h
      exact hanti w v h.2 h.1

/-- 祖先偏序，其中每个顶点的所有前驱构成一条链。 -/
class Ancestry (ι : Type*) extends PartialOrder ι where
  predecessors_total : ∀ {a b c : ι}, le a c → le b c → le a b ∨ le b a

namespace Ancestry

open scoped Classical
variable {ι : Type*} [A : Ancestry ι]
local instance : PartialOrder ι := A.toPartialOrder

/-- 祖先序中的非空有限区间。 -/
def segments : SegmentSystem ι :=
  intervalSystem (· ≤ ·) (fun _ => le_rfl) (fun _ _ => le_antisymm)

end Ancestry

def ForestNode := {hw : ℕ × List ℕ // 1 ≤ hw.1 ∧ hw.2.length ≤ hw.1}

def ForestAncestor (a b : ForestNode) : Prop :=
  a.val.1 = b.val.1 ∧ a.val.2.IsPrefix b.val.2

@[instance_reducible] def forestAncestry : Ancestry ForestNode where
  le := ForestAncestor
  lt a b := ForestAncestor a b ∧ ¬ ForestAncestor b a
  le_refl a := ⟨rfl, List.prefix_refl _⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  le_antisymm a b hab hba := by
    apply Subtype.ext
    exact Prod.ext hab.1 (hab.2.sublist.antisymm hba.2.sublist)
  predecessors_total hab hac := by
    rcases List.prefix_or_prefix_of_prefix hab.2 hac.2 with h | h
    · exact Or.inl ⟨hab.1.trans hac.1.symm, h⟩
    · exact Or.inr ⟨hac.1.trans hab.1.symm, h⟩

def forestSegments : SegmentSystem ForestNode :=
  Ancestry.segments (A := forestAncestry)

/-- 所有有限字上的前缀序，明确与其字典序区分。 -/
@[instance_reducible] def infiniteAncestry : Ancestry (List ℕ) where
  le := List.IsPrefix
  lt a b := a.IsPrefix b ∧ ¬ b.IsPrefix a
  le_refl := List.prefix_refl
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm _ _ hab hba := hab.sublist.antisymm hba.sublist
  predecessors_total := List.prefix_or_prefix_of_prefix

/-- 由所有有限字组成的无穷高度树，包含作为根的空字。 -/
def infiniteSegments : SegmentSystem (List ℕ) :=
  Ancestry.segments (A := infiniteAncestry)

abbrev ForestDual := forestSegments.Dual
abbrev InfinitePredual := infiniteSegments.CoordinatePredual

namespace Diamond

/-- 各阶段的边，保留其父边、子编号及所在侧。 -/
@[reducible] def Edge : ℕ → Type
  | 0 => Unit
  | n + 1 => Edge n × ℕ × Bool

/-- 每次替换时，每条父边都获得可数无穷多个互异的新顶点。 -/
@[reducible] def Vertex : ℕ → Type
  | 0 => Bool
  | n + 1 => Vertex n ⊕ (Edge n × ℕ)

def endpoint : (n : ℕ) → Edge n → Bool → Vertex n
  | 0, _, b => b
  | n + 1, (e, _, false), false => Sum.inl (endpoint n e false)
  | _ + 1, (e, i, false), true => Sum.inr (e, i)
  | _ + 1, (e, i, true), false => Sum.inr (e, i)
  | n + 1, (e, _, true), true => Sum.inl (endpoint n e true)

/-- 无向替换图。 -/
def graph (n : ℕ) : SimpleGraph (Vertex n) :=
  SimpleGraph.fromRel (fun u v => ∃ e : Edge n, u = endpoint n e false ∧ v = endpoint n e true)

/-- 最终各边的长度为 2⁻ᵏ，由此得到归一化图的最短路度量。 -/
def distance (k : ℕ) (u v : Vertex k) : ℝ :=
  ((graph k).dist u v : ℝ) / (Nat.cast 2 : ℝ) ^ k

end Diamond

theorem headline_all_pairs :
    (∀ (k : ℕ) (f : Diamond.Vertex k → ForestDual) (D s : ℝ),
      0 < s → (∀ u v,s*Diamond.distance k u v ≤ ‖f u-f v‖ ∧
        ‖f u-f v‖ ≤ D*s*Diamond.distance k u v) → 1+(k:ℝ)/4 ≤ D^2) ∧
    (∀ (k : ℕ) (f : Diamond.Vertex k → InfinitePredual) (D s : ℝ),
      0 < s → (∀ u v,s*Diamond.distance k u v ≤ ‖f u-f v‖ ∧
        ‖f u-f v‖ ≤ D*s*Diamond.distance k u v) → 1+(k:ℝ)/4 ≤ D^2) := by

  sorry

end DiamondDistortion

end

end OAI

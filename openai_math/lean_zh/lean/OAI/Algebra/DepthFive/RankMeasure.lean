import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 有限维情形下秩的计算

微分与乘法所给的度量，是将线性映射组成的线性族
作用于多项式得到的。其秩的研究可以独立于
该族的构造以及齐次空间的选取。
-/

noncomputable section

open scoped BigOperators

namespace Problem335
namespace RankMeasure

universe u v w x y

variable {K : Type u} [Field K]
variable {P : Type v} [AddCommGroup P] [Module K P]
variable {V : Type w} [AddCommGroup V] [Module K V]
variable {W : Type x} [AddCommGroup W] [Module K W]
variable {Z : Type y} [AddCommGroup Z] [Module K Z]

/-- 线性映射的自然数值秩。下文使用此秩时，源空间总是
有限维的，或者映射显式地经由某个有限维空间分解。 -/
def mapRank (f : V →ₗ[K] W) : ℕ := Module.finrank K (LinearMap.range f)

@[simp] theorem mapRank_zero : mapRank (0 : V →ₗ[K] W) = 0 := by
  rw [mapRank, LinearMap.range_zero, finrank_bot]

theorem mapRank_smul (f : V →ₗ[K] W) (a : K) (ha : a ≠ 0) :
    mapRank (a • f) = mapRank f := by
  unfold mapRank
  rw [LinearMap.range_smul f a ha]

theorem mapRank_smul_le [FiniteDimensional K V] (f : V →ₗ[K] W) (a : K) :
    mapRank (a • f) ≤ mapRank f := by
  exact Submodule.finrank_mono (LinearMap.range_smul_le_range f a)

theorem mapRank_add_le [FiniteDimensional K V] (f g : V →ₗ[K] W) :
    mapRank (f + g) ≤ mapRank f + mapRank g := by
  have h := LinearMap.rank_add_le f g
  rw [LinearMap.rank, LinearMap.rank, LinearMap.rank,
    ← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    ← Module.finrank_eq_rank] at h
  exact_mod_cast h

theorem mapRank_sum_le [FiniteDimensional K V] {ι : Type*}
    (s : Finset ι) (f : ι → V →ₗ[K] W) :
    mapRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mapRank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (mapRank_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mapRank_comp_le_left [FiniteDimensional K Z]
    (f : V →ₗ[K] Z) (g : Z →ₗ[K] W) :
    mapRank (g.comp f) ≤ mapRank g := by
  apply Submodule.finrank_mono
  rw [LinearMap.range_comp]
  exact LinearMap.map_le_range

theorem mapRank_comp_le_right [FiniteDimensional K V]
    (f : V →ₗ[K] Z) (g : Z →ₗ[K] W) :
    mapRank (g.comp f) ≤ mapRank f := by
  unfold mapRank
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le g (LinearMap.range f)

/-- 经由有限维中间空间的分解给出秩的上界。 -/
theorem mapRank_factor_le [FiniteDimensional K Z]
    (f : V →ₗ[K] Z) (g : Z →ₗ[K] W) :
    mapRank (g.comp f) ≤ Module.finrank K Z :=
  (mapRank_comp_le_left f g).trans g.finrank_range_le

/-- 选用有限基，可将此处定义的秩与矩阵秩等同。 -/
theorem mapRank_eq_matrixRank {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (bV : Module.Basis ι K V) (bW : Module.Basis κ K W) (f : V →ₗ[K] W) :
    mapRank f = (LinearMap.toMatrix bV bW f).rank := by
  classical
  rw [Matrix.rank_eq_finrank_range_toLin _ bW bV]
  rw [Matrix.toLin_toMatrix]
  rfl

/-- 将受限映射的余域视为子空间还是环境空间，
不影响其秩。 -/
theorem mapRank_subtype_comp (S : Submodule K W) (f : V →ₗ[K] S) :
    mapRank (S.subtype.comp f) = mapRank f := by
  unfold mapRank
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective S.subtype S.injective_subtype f.range).finrank_eq.symm

/-- 将线性算子族的源空间限制到一个选定的齐次子空间，
余域仍取环境空间。这样可以避免在目标齐次空间的不同等价描述
之间作不必要的转移。 -/
def restrictFamily (F : P →ₗ[K] (V →ₗ[K] W)) (S : Submodule K V) :
    P →ₗ[K] (S →ₗ[K] W) where
  toFun p := (F p).comp S.subtype
  map_add' p q := by ext x; simp
  map_smul' a p := by ext x; simp

@[simp] theorem restrictFamily_apply (F : P →ₗ[K] (V →ₗ[K] W))
    (S : Submodule K V) (p : P) (x : S) :
    restrictFamily F S p x = F p x := rfl

/-- 对于算子的乘积，只需证明先作用的部分将源子空间
映入一个有限维中间子空间。 -/
theorem mapRank_restrict_factor_le (S : Submodule K V) (I : Submodule K Z)
    [FiniteDimensional K I] (f : V →ₗ[K] Z) (g : Z →ₗ[K] W)
    (hf : ∀ x : S, f x ∈ I) :
    mapRank ((g.comp f).comp S.subtype) ≤ Module.finrank K I := by
  let f' : S →ₗ[K] I := (f.comp S.subtype).codRestrict I hf
  have h : (g.comp f).comp S.subtype = (g.comp I.subtype).comp f' := by
    ext x
    rfl
  rw [h]
  exact mapRank_factor_le f' (g.comp I.subtype)

/-- 与一族线性依赖于参数的线性映射相伴的秩度量。 -/
def measure (F : P →ₗ[K] (V →ₗ[K] W)) (p : P) : ℕ := mapRank (F p)

@[simp] theorem measure_zero (F : P →ₗ[K] (V →ₗ[K] W)) :
    measure F 0 = 0 := by
  simp [measure]

theorem measure_smul (F : P →ₗ[K] (V →ₗ[K] W)) (a : K) (ha : a ≠ 0) (p : P) :
    measure F (a • p) = measure F p := by
  simpa only [measure, map_smul] using mapRank_smul (F p) a ha

theorem measure_smul_le [FiniteDimensional K V]
    (F : P →ₗ[K] (V →ₗ[K] W)) (a : K) (p : P) :
    measure F (a • p) ≤ measure F p := by
  simpa only [measure, map_smul] using mapRank_smul_le (F p) a

theorem measure_add_le [FiniteDimensional K V]
    (F : P →ₗ[K] (V →ₗ[K] W)) (p q : P) :
    measure F (p + q) ≤ measure F p + measure F q := by
  simpa only [measure, map_add] using mapRank_add_le (F p) (F q)

theorem measure_sum_le [FiniteDimensional K V] {ι : Type*}
    (F : P →ₗ[K] (V →ₗ[K] W)) (s : Finset ι) (p : ι → P) :
    measure F (∑ i ∈ s, p i) ≤ ∑ i ∈ s, measure F (p i) := by
  simpa only [measure, map_sum] using mapRank_sum_le s (fun i => F (p i))

/-- 标量系数不增加秩的上界，零系数也包括在内。 -/
theorem measure_sum_smul_le [FiniteDimensional K V] {ι : Type*}
    (F : P →ₗ[K] (V →ₗ[K] W)) (s : Finset ι) (a : ι → K) (p : ι → P) :
    measure F (∑ i ∈ s, a i • p i) ≤ ∑ i ∈ s, measure F (p i) := by
  refine (measure_sum_le F s _).trans ?_
  exact Finset.sum_le_sum fun i _ => measure_smul_le F (a i) (p i)

/-- 将至多 `s.card` 个秩不超过 `B` 的项相加，所得的秩至多为
`s.card * B`。这是加法层中的门计数步骤。 -/
theorem measure_sum_smul_le_card_mul [FiniteDimensional K V] {ι : Type*}
    (F : P →ₗ[K] (V →ₗ[K] W)) (s : Finset ι) (a : ι → K) (p : ι → P)
    (B : ℕ) (hB : ∀ i ∈ s, measure F (p i) ≤ B) :
    measure F (∑ i ∈ s, a i • p i) ≤ s.card * B := by
  refine (measure_sum_smul_le F s a p).trans ?_
  simpa using Finset.sum_le_sum hB

/-- 每个加项可以经由各自的有限维中间空间分解，
分别固定各因子的双次数时就属于这种情形。 -/
theorem mapRank_sum_factor_le [FiniteDimensional K V] {ι : Type*}
    {Z' : ι → Type y} [∀ i, AddCommGroup (Z' i)] [∀ i, Module K (Z' i)]
    [∀ i, FiniteDimensional K (Z' i)] (s : Finset ι)
    (f : ∀ i, V →ₗ[K] Z' i) (g : ∀ i, Z' i →ₗ[K] W) :
    mapRank (∑ i ∈ s, (g i).comp (f i)) ≤
      ∑ i ∈ s, Module.finrank K (Z' i) := by
  refine (mapRank_sum_le s _).trans ?_
  exact Finset.sum_le_sum fun i _ => mapRank_factor_le (f i) (g i)

theorem measure_le_sum_of_factorizations [FiniteDimensional K V] {ι : Type*}
    {Z' : ι → Type y} [∀ i, AddCommGroup (Z' i)] [∀ i, Module K (Z' i)]
    [∀ i, FiniteDimensional K (Z' i)]
    (F : P →ₗ[K] (V →ₗ[K] W)) (p : P) (s : Finset ι)
    (f : ∀ i, V →ₗ[K] Z' i) (g : ∀ i, Z' i →ₗ[K] W)
    (hF : F p = ∑ i ∈ s, (g i).comp (f i)) :
    measure F p ≤ ∑ i ∈ s, Module.finrank K (Z' i) := by
  rw [measure, hF]
  exact mapRank_sum_factor_le s f g

end RankMeasure
end Problem335

end

end OAI

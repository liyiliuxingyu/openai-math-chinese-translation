/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.NormalSlicePurity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace OAI.AlgebraicTopology.LocalHomology.FlattenedSupport

/-!
# 拉平后的支撑集附近的相对同调

径向压缩到乘积范数下的小球中时，法向坐标为零的平面保持不变。
再与拉平坐标卡的逆映射复合，得到从法切片模型到由小开邻域
及其中支撑集的补集组成的空间对的同胚，可沿此同胚
转移同调计算结果和归一化的类。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Topology

section
namespace Singular

variable {M : Type} [TopologicalSpace M]
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)

section

variable (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (x : M) (hx : x ∈ e.source)
include hx

omit [NormedSpace ℝ E] in
/-- 由坐标卡的像是开集，可选取正的坐标球半径。 -/
theorem exists_flattenedSupportRadius :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (e x) r ⊆ e.target :=
  Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)

end

/-- 若径向压缩的中心在法向坐标为零的平面上，则压缩前后属于该平面的条件等价。 -/
theorem univBall_normal_eq_zero_iff (a : E) (r : ℝ) (hr : 0 < r)
    (v : E × (Fin c → ℂ)) :
    (OpenPartialHomeomorph.univBall (a, (0 : Fin c → ℂ)) r v).2 = 0 ↔ v.2 = 0 := by
  rw [OpenPartialHomeomorph.univBall, dite_eq_left hr]
  change (r • ((Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v) + (a, (0 : Fin c → ℂ))).2 = 0 ↔ _
  have hs : (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ ≠ 0 := by positivity
  simp only [Prod.snd_add, Prod.smul_snd, add_zero, smul_eq_zero, hr.ne', hs, false_or]

variable (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (x : M) (hx : x ∈ e.source)

include hx

def flattenedSupportRadius : ℝ := (exists_flattenedSupportRadius E c e x hx).choose

omit [NormedSpace ℝ E] in
theorem flattenedSupportRadius_pos : 0 < flattenedSupportRadius E c e x hx :=
  (exists_flattenedSupportRadius E c e x hx).choose_spec.1

omit [NormedSpace ℝ E] in
theorem ball_flattenedSupportRadius_subset :
    Metric.ball (e x) (flattenedSupportRadius E c e x hx) ⊆ e.target :=
  (exists_flattenedSupportRadius E c e x hx).choose_spec.2

/-- 设 `M` 为拓扑空间，`E` 为实赋范向量空间，`e` 为从 `M` 的一个开
子集到 `E × ℂ^c` 的坐标卡，且 `x` 在其定义域中。选取正半径，使以
`e(x)` 为中心的球包含于坐标卡的像内。这个开嵌入先通过径向压缩将整个 `E × ℂ^c`
同胚地映到该球上，再应用 `e⁻¹`。 -/
def flattenedSupportEmbedding : OpenPartialHomeomorph (E × (Fin c → ℂ)) M :=
  (OpenPartialHomeomorph.univBall (e x) (flattenedSupportRadius E c e x hx)).trans e.symm

theorem flattenedSupportEmbedding_source :
    (flattenedSupportEmbedding E c e x hx).source = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ⟨by simp, ?_⟩
  apply ball_flattenedSupportRadius_subset E c e x hx
  rw [← OpenPartialHomeomorph.univBall_target (e x)
    (flattenedSupportRadius_pos E c e x hx)]
  exact (OpenPartialHomeomorph.univBall (e x)
    (flattenedSupportRadius E c e x hx)).map_source (by simp)

/-- 设 `M` 为拓扑空间，`E` 为实赋范向量空间，`e` 为从 `M` 的一个开
子集到 `E × ℂ^c` 的坐标卡，且 `x` 在其定义域中。这里给出 `x` 的一个开邻域，
它是坐标卡的像内以 `e(x)` 为中心选定的正半径球在 `e` 下的原像。 -/
def flattenedSupportNeighborhood : TopologicalSpace.Opens M :=
  ⟨(flattenedSupportEmbedding E c e x hx).target,
    (flattenedSupportEmbedding E c e x hx).open_target⟩

theorem flattenedSupportNeighborhood_subset_source :
    (flattenedSupportNeighborhood E c e x hx : Set M) ⊆ e.source :=
  fun _ hy => hy.1

/-- 设 `M` 为拓扑空间，`E` 为实赋范向量空间，`e` 为从 `M` 的一个开
子集到 `E × ℂ^c` 的坐标卡，且 `x` 在其定义域中。此同胚将 `E × ℂ^c` 与
在坐标卡的像内以 `e(x)` 为中心选定的球的原像等同起来。先将
乘积空间径向压缩到该球上，再应用 `e⁻¹`。 -/
def flattenedSupportHomeomorph :
    (E × (Fin c → ℂ)) ≃ₜ flattenedSupportNeighborhood E c e x hx :=
  (((Homeomorph.setCongr (flattenedSupportEmbedding_source E c e x hx)).trans
    (Homeomorph.Set.univ _)).symm).trans
      (flattenedSupportEmbedding E c e x hx).toHomeomorphSourceTarget

theorem flattenedSupportHomeomorph_coordinates (v : E × (Fin c → ℂ)) :
    e (flattenedSupportHomeomorph E c e x hx v) =
      OpenPartialHomeomorph.univBall (e x) (flattenedSupportRadius E c e x hx) v := by
  apply e.right_inv
  apply ball_flattenedSupportRadius_subset E c e x hx
  rw [← OpenPartialHomeomorph.univBall_target (e x)
    (flattenedSupportRadius_pos E c e x hx)]
  exact (OpenPartialHomeomorph.univBall (e x)
    (flattenedSupportRadius E c e x hx)).map_source (by simp)

variable (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (h0 : (e x).2 = 0)

include hS h0

theorem flattenedSupportHomeomorph_mem_support_iff (v : E × (Fin c → ℂ)) :
    (flattenedSupportHomeomorph E c e x hx v : M) ∈ S ↔ v.2 = 0 := by
  rw [hS _ (flattenedSupportNeighborhood_subset_source E c e x hx
    (flattenedSupportHomeomorph E c e x hx v).2), flattenedSupportHomeomorph_coordinates]
  have he : e x = ((e x).1, (0 : Fin c → ℂ)) := Prod.ext rfl h0
  rw [he]
  exact univBall_normal_eq_zero_iff E c _ _ (flattenedSupportRadius_pos E c e x hx) v

/-- 设 `M` 为拓扑空间，`E` 为实赋范向量空间，`e` 为从 `M` 的一个开
子集到 `E × ℂ^c` 的坐标卡，且 `x` 在其定义域中。设子集 `S ⊆ M` 在该
坐标卡中由法向坐标为零刻画，且 `x ∈ S`。令 `W` 为
以 `e(x)` 为中心所选球的原像。将径向压缩与 `e⁻¹` 依次复合，限制后得到同胚
`E × (ℂ^c \ {0}) ≃ W \ S`。 -/
def flattenedSupportComplementHomeomorph :
    {v : E × (Fin c → ℂ) | v.2 ≠ 0} ≃ₜ
      {w : flattenedSupportNeighborhood E c e x hx | (w : M) ∉ S} :=
  (flattenedSupportHomeomorph E c e x hx).subtype fun v =>
    not_congr (flattenedSupportHomeomorph_mem_support_iff E c e x hx S hS h0 v).symm

/-- 设 `M` 为拓扑空间，`E` 为实赋范向量空间，`e` 为从 `M` 的一个开
子集到 `E × ℂ^c` 的坐标卡，且 `x` 在其定义域中。设子集 `S ⊆ M` 在该
坐标卡中由法向坐标为零刻画，且 `x ∈ S`。令 `W` 为
以 `e(x)` 为中心所选球的原像。拓扑空间对的这个同构 `(E × ℂ^c, E × (ℂ^c \ {0})) ≅
(W,W \ S)` 由径向压缩到该球后再应用 `e⁻¹` 得到。 -/
def flattenedSupportPairIso : _root_.OAI.AlgebraicTopology.LocalHomology.NormalSlicePurity.Singular.normalSlicePair E c ≅
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (flattenedSupportNeighborhood E c e x hx) S where
  hom := TopPair.ofHom
    (TopCat.ofHom ⟨flattenedSupportHomeomorph E c e x hx,
      (flattenedSupportHomeomorph E c e x hx).continuous⟩)
    (TopCat.ofHom ⟨flattenedSupportComplementHomeomorph E c e x hx S hS h0,
      (flattenedSupportComplementHomeomorph E c e x hx S hS h0).continuous⟩) (by ext v; rfl)
  inv := TopPair.ofHom
    (TopCat.ofHom ⟨(flattenedSupportHomeomorph E c e x hx).symm,
      (flattenedSupportHomeomorph E c e x hx).symm.continuous⟩)
    (TopCat.ofHom ⟨(flattenedSupportComplementHomeomorph E c e x hx S hS h0).symm,
      (flattenedSupportComplementHomeomorph E c e x hx S hS h0).symm.continuous⟩) (by ext v; rfl)
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v
      exact (flattenedSupportComplementHomeomorph E c e x hx S hS h0).left_inv v
    · ext v
      exact (flattenedSupportHomeomorph E c e x hx).left_inv v
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v
      exact (flattenedSupportComplementHomeomorph E c e x hx S hS h0).right_inv v
    · ext v
      exact (flattenedSupportHomeomorph E c e x hx).right_inv v

/-- 设 `M` 为拓扑空间，`E` 为实赋范向量空间，`e` 为从 `M` 的一个开
子集到 `E × ℂ^c` 的坐标卡，且 `x` 在其定义域中。设子集 `S ⊆ M` 在该
坐标卡中由法向坐标为零刻画，且 `x ∈ S`。令 `W` 为
以 `e(x)` 为中心所选球的原像。同构 `H_n(W,W \ S;ℚ) ≅ H_n(ℂ^c,ℂ^c \ {0};ℚ)` 利用该
坐标卡，并将 `E` 坐标收缩到零。 -/
def flattenedSupportRelativeHomologyIso (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (flattenedSupportNeighborhood E c e x hx) S) n ≅
        _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ c) n :=
  ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor ℚ n).mapIso (flattenedSupportPairIso E c e x hx S hS h0).symm) ≪≫
    _root_.OAI.AlgebraicTopology.LocalHomology.NormalSlicePurity.Singular.normalSliceRelativeHomologyIso E c n

/-- 将固定且精确归一化的复法向类转移过来，便得到该局部类。 -/
def flattenedSupportNormalClass :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (flattenedSupportNeighborhood E c e x hx) S) (2 * c) :=
  (flattenedSupportRelativeHomologyIso E c e x hx S hS h0 (2 * c)).inv.hom
    (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c)

end Singular
end

end

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Topology

section
namespace Singular

variable {M : Type} [TopologicalSpace M]
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)

variable (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (x : M) (hx : x ∈ e.source)

include hx

@[simp] theorem flattenedSupportEmbedding_zero : flattenedSupportEmbedding E c e x hx 0 = x := by
  change e.symm (OpenPartialHomeomorph.univBall (e x) _ 0) = x
  rw [OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hx]

theorem mem_flattenedSupportNeighborhood : x ∈ flattenedSupportNeighborhood E c e x hx := by
  have h := (flattenedSupportEmbedding E c e x hx).map_source
    (show 0 ∈ (flattenedSupportEmbedding E c e x hx).source by
      rw [flattenedSupportEmbedding_source]; trivial)
  change x ∈ (flattenedSupportEmbedding E c e x hx).target
  simpa only [flattenedSupportEmbedding_zero] using h

@[simp] theorem flattenedSupportHomeomorph_apply (v : E × (Fin c → ℂ)) :
    (flattenedSupportHomeomorph E c e x hx v : M) =
      flattenedSupportEmbedding E c e x hx v := rfl

variable (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (h0 : (e x).2 = 0)

include hS h0

@[simp] theorem flattenedSupportNormalClass_normalization :
    (flattenedSupportRelativeHomologyIso E c e x hx S hS h0 (2 * c)).hom.hom
      (flattenedSupportNormalClass E c e x hx S hS h0) = _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c :=
  ConcreteCategory.congr_hom
    (flattenedSupportRelativeHomologyIso E c e x hx S hS h0 (2 * c)).inv_hom_id _

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.FlattenedSupport

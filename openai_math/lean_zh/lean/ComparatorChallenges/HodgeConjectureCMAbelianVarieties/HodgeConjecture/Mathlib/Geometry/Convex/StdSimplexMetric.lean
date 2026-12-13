/-
This file has been modified.（本文件已经修改。）
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.Real.Lemmas

namespace OAI.Geometry.Foundations.ConvexStdSimplexMetric

open _root_.Convexity
open _root_.Convexity.StdSimplex

/-! 有限实标准单纯形配备由其重心权重给出的度量。 -/

noncomputable section

namespace Convexity
open _root_.Convexity
namespace StdSimplex
open _root_.Convexity
open _root_.Convexity.StdSimplex

/-- 重心坐标上的上确界度量，保持标准单纯形的拓扑。 -/
instance metricSpace (ι : Type*) [Fintype ι] : MetricSpace (StdSimplex ℝ ι) :=
  (isEmbedding_toFun_comp_weights ℝ ι).comapMetricSpace (fun x => (x.weights : ι → ℝ))

/-- 实单纯形中一点的重心坐标。 -/
scoped instance _root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.coeFn (ι : Type*) : CoeFun (StdSimplex ℝ ι) (fun _ => ι → ℝ) :=
  ⟨fun x => x.weights⟩

/-- 用总和为一的非负坐标构造有限单纯形。 -/
def ofCoordinates {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hn : ∀ i, 0 ≤ x i) (ht : ∑ i, x i = 1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm x
  nonneg i := by simpa using hn i
  total := by simpa [Finsupp.sum_fintype] using ht

@[simp]
theorem ofCoordinates_weights {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hn : ∀ i, 0 ≤ x i) (ht : ∑ i, x i = 1) (i : ι) :
    (ofCoordinates x hn ht).weights i = x i := by simp [ofCoordinates]

/-- 粘合顶点后有限单纯形的坐标。 -/
theorem weights_map_sum {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (w : StdSimplex ℝ X) (y : Y) :
    (map f w).weights y = ∑ x with f x = y, w.weights x := by
  classical
  simp [map, Finsupp.mapDomain_apply, Finsupp.sum_fintype,
    Finsupp.single_apply, Finset.sum_filter]

/-- 有限重心坐标向量构成凸集。 -/
theorem convex_range_weights (ι : Type*) [Fintype ι] :
    Convex ℝ (Set.range (fun x : StdSimplex ℝ ι => (x.weights : ι → ℝ))) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ c d hc hd hcd
  refine ⟨ofCoordinates (c • (u.weights : ι → ℝ) + d • (v.weights : ι → ℝ)) ?_ ?_, ?_⟩
  · intro i
    exact add_nonneg (mul_nonneg hc (u.weights_nonneg i))
      (mul_nonneg hd (v.weights_nonneg i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, total_of_fintype, mul_one, hcd]
  · funext i
    simp

/-- 非空有限标准单纯形可利用其坐标收缩到一点。 -/
instance contractibleSpace (ι : Type*) [Fintype ι] [Nonempty ι] :
    ContractibleSpace (StdSimplex ℝ ι) := by
  classical
  let coord : StdSimplex ℝ ι → ι → ℝ := fun x => x.weights
  let a : StdSimplex ℝ ι := single (Classical.choice ‹Nonempty ι›)
  let : ContractibleSpace (Set.range coord) :=
    (convex_range_weights ι).contractibleSpace ⟨coord a, ⟨a, rfl⟩⟩
  exact (isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph.contractibleSpace

/-- 有限坐标上的线性映射与对重心权重施加映射所得的结果一致。 -/
theorem map_coordinates {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (w : StdSimplex ℝ X) :
    ((map f w).weights : Y → ℝ) = FunOnFinite.linearMap ℝ ℝ f (w.weights : X → ℝ) := by
  simp [map, FunOnFinite.linearMap]
  rfl

/-- 距离等于重心坐标向量之间的上确界距离。 -/
theorem dist_eq_weights {ι : Type*} [Fintype ι] (x y : StdSimplex ℝ ι) :
    dist x y = dist (x.weights : ι → ℝ) (y.weights : ι → ℝ) := rfl

/-- 由已知表示重心坐标的向量还原单纯形中的点。 -/
def ofMemRange {ι : Type*} (x : ι → ℝ)
    (hx : x ∈ Set.range (fun y : StdSimplex ℝ ι => (y.weights : ι → ℝ))) :
    StdSimplex ℝ ι := Classical.choose hx

@[simp]
theorem ofMemRange_weights {ι : Type*} (x : ι → ℝ)
    (hx : x ∈ Set.range (fun y : StdSimplex ℝ ι => (y.weights : ι → ℝ))) :
    ((ofMemRange x hx).weights : ι → ℝ) = x := Classical.choose_spec hx

/-- 有限实单纯形从其坐标的取值范围继承局部道路连通性。 -/
instance locallyPathConnectedSpace (ι : Type*) [Fintype ι] :
    LocallyPathConnectedSpace (StdSimplex ℝ ι) := by
  let : LocallyPathConnectedSpace
      (Set.range (fun x : StdSimplex ℝ ι => (x.weights : ι → ℝ))) :=
    (convex_range_weights ι).locallyPathConnectedSpace
  exact (isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph.symm.locallyPathConnectedSpace

/-- 重心坐标等距地实现选定的度量。 -/
theorem isometry_weights (ι : Type*) [Fintype ι] :
    Isometry (fun x : StdSimplex ℝ ι => (x.weights : ι → ℝ)) :=
  Isometry.of_dist_eq fun x y => (dist_eq_weights x y).symm

end StdSimplex
end Convexity

end

end OAI.Geometry.Foundations.ConvexStdSimplexMetric

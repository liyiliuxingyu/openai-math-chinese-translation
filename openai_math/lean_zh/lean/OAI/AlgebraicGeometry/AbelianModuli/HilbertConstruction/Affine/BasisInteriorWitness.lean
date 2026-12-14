import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Affine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 仿射基的凸包的一个内点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.BasisInteriorWitness

noncomputable section

/-! 给定有限仿射基，可以显式给出
其凸包的一个内点。利用连续的重心坐标
均为正这一条件，可以得到重心的一个开邻域。 -/
open Set
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem affineBasis_centroid_mem_interior {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ E) :
    Finset.univ.centroid ℝ b ∈ interior (convexHull ℝ (range b)) := by
  have : Nonempty ι := b.nonempty
  let U : Set E := {x | ∀ i, 0 < b.coord i x}
  have hU : IsOpen U := by
    simpa only [U, Set.ofPred_forall] using isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const
      (AffineMap.continuous_linear_iff.mp (b.coord i).linear.continuous_of_finiteDimensional))
  have hsub : U ⊆ convexHull ℝ (range b) := by
    intro x hx
    rw [b.convexHull_eq_nonneg_coord]
    exact fun i => (hx i).le
  apply interior_maximal hsub hU
  intro i
  rw [b.coord_apply_centroid (Finset.mem_univ i)]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr Finset.univ_nonempty))

theorem convexHull_interior_nonempty_of_affineSpan_eq_top {s : Set E}
    (hs : affineSpan ℝ s = ⊤) : (interior (convexHull ℝ s)).Nonempty := by
  obtain ⟨t, hts, b, hb⟩ := AffineBasis.exists_affine_subbasis hs
  have ht : t.Finite := b.setFinite
  let : Fintype t := ht.fintype
  have hrange : range b ⊆ s := by
    rw [hb, Subtype.range_coe_subtype]
    exact hts
  exact ⟨Finset.univ.centroid ℝ b,
    interior_mono (convexHull_mono hrange) (affineBasis_centroid_mem_interior b)⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.BasisInteriorWitness

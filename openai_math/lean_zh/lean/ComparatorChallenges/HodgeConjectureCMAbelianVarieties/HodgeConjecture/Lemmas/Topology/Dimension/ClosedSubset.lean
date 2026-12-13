/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Topology.KrullDimension

namespace OAI.Topology.Dimension.ClosedSubset

/-!
# 真闭子集的维数下降

真闭子空间中不可约闭子集构成的链可以通过添加整个不可约
环境空间来延长。因此，转到真闭子空间后，有限的维数上界
严格下降。这一结论涉及 Krull 维数，并不涉及解析空间的
奇异同调或层同调。
-/

section

open _root_.Topology _root_.TopologicalSpace _root_.Order

variable {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]

/-- 不可约空间的真闭子空间的维数严格小于
环境空间维数的任意有限上界。空子空间的维数为 `⊥`，
故此结论也涵盖零维情形。 -/
theorem topologicalKrullDim_lt_of_isClosed_of_ne_univ {S : Set X}
    (hS : IsClosed S) (hproper : S ≠ Set.univ) {n : ℕ}
    (hdim : topologicalKrullDim X ≤ n) : topologicalKrullDim S < n := by
  apply krullDim_lt_coe_iff.mpr
  intro l
  let φ := IrreducibleCloseds.map (Subtype.val : S → X) continuous_subtype_val
  have hφ : StrictMono φ :=
    IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
  let topX : IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hlast : (l.map φ hφ).last < topX := by
    refine lt_of_le_of_ne (fun _ _ => Set.mem_univ _) ?_
    intro he
    have hsub : (φ l.last : Set X) ⊆ S :=
      closure_minimal (by rintro _ ⟨x, _, rfl⟩; exact x.2) hS
    have he' : φ l.last = topX := he
    rw [he'] at hsub
    exact hproper (Set.Subset.antisymm (Set.subset_univ S) hsub)
  have hle := (LTSeries.length_le_krullDim ((l.map φ hφ).snoc topX hlast)).trans hdim
  have hnat : l.length + 1 ≤ n := by
    have hlen : ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ n := by simpa using hle
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hlen)
  omega

end

end OAI.Topology.Dimension.ClosedSubset

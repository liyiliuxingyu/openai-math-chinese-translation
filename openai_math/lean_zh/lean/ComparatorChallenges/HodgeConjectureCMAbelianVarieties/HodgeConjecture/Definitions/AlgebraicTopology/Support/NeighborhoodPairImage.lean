/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FlattenedSupport

namespace OAI.AlgebraicTopology.Support.NeighborhoodPairImage

/-!
# 沿嵌入转移邻域与支撑构成的空间对

嵌入将一个邻域及其中支撑的补集分别与二者的像
等同。只需在该邻域内，点属于支撑的条件在映射前后相同。因此，
开嵌入能将辅助代数开集中的共尾法向邻域族转移到原来的
环境空间中。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Topology

section
namespace Singular

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (f : M → N) (hf : IsEmbedding f) (W B : Set M) (S : Set N)
  (hS : ∀ w ∈ W, w ∈ B ↔ f w ∈ S)

/-- 设 `f : M → N` 为拓扑空间的嵌入，且有子集 `W, B ⊆ M` 和 `S ⊆ N`。
假设对每个 `w ∈ W`，`w ∈ B` 当且仅当 `f(w) ∈ S`。限制 `f` 得到同胚
`W \ B ≃ f(W) \ S`，其中两集合均赋予子空间拓扑。 -/
def neighborhoodSupportComplementImageHomeomorph :
    {w : W | (w : M) ∉ B} ≃ₜ {v : f '' W | (v : N) ∉ S} :=
  (hf.homeomorphImage W).subtype fun w => not_congr (hS w w.2)

/-- 设 `f : M → N` 为拓扑空间的嵌入，且有子集 `W, B ⊆ M` 和 `S ⊆ N`。
假设对每个 `w ∈ W`，`w ∈ B` 当且仅当 `f(w) ∈ S`。这里给出拓扑空间对的
同构 `(W, W \ B) ≅ (f(W), f(W) \ S)`，其在两个空间上的映射都是
`f` 的限制。 -/
def neighborhoodSupportPairImageIso :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W B ≅
      _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (f '' W) S where
  hom := TopPair.ofHom
    (TopCat.ofHom ⟨hf.homeomorphImage W, (hf.homeomorphImage W).continuous⟩)
    (TopCat.ofHom ⟨neighborhoodSupportComplementImageHomeomorph f hf W B S hS,
      (neighborhoodSupportComplementImageHomeomorph f hf W B S hS).continuous⟩)
    (by ext w; rfl)
  inv := TopPair.ofHom
    (TopCat.ofHom ⟨(hf.homeomorphImage W).symm, (hf.homeomorphImage W).symm.continuous⟩)
    (TopCat.ofHom ⟨(neighborhoodSupportComplementImageHomeomorph f hf W B S hS).symm,
      (neighborhoodSupportComplementImageHomeomorph f hf W B S hS).symm.continuous⟩)
    (by ext w; rfl)
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w
      exact (neighborhoodSupportComplementImageHomeomorph f hf W B S hS).left_inv w
    · ext w
      exact (hf.homeomorphImage W).left_inv w
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext w
      exact (neighborhoodSupportComplementImageHomeomorph f hf W B S hS).right_inv w
    · ext w
      exact (hf.homeomorphImage W).right_inv w

/-- 设 `f : M → N` 为拓扑空间的嵌入，且有子集 `W, B ⊆ M` 和 `S ⊆ N`。
假设对每个 `w ∈ W`，`w ∈ B` 当且仅当 `f(w) ∈ S`。沿 `f` 拉回得到
相对奇异上同调上的有理向量空间同构
`H^n(f(W), f(W) \ S; ℚ) ≅ H^n(W, W \ B; ℚ)`。 -/
def neighborhoodSupportPairImageCohomologyIso (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (f '' W) S) n ≅
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W B) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
    (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualIso
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).mapIso (neighborhoodSupportPairImageIso f hf W B S hS)))

/-- 设 `f : M → N` 为拓扑空间的嵌入，且有子集 `W, B ⊆ M` 和 `S ⊆ N`。
假设对每个 `w ∈ W`，`w ∈ B` 当且仅当 `f(w) ∈ S`。此有理线性同构
`H^n(f(W), f(W) \ S; ℚ) ≃ H^n(W, W \ B; ℚ)` 是沿
`f` 的各个限制拉回相对奇异上链得到的。 -/
def neighborhoodSupportPairImageCohomologyEquiv (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (f '' W) S) n ≃ₗ[ℚ]
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W B) n :=
  (neighborhoodSupportPairImageCohomologyIso f hf W B S hS n).toLinearEquiv

end Singular
end

end

end OAI.AlgebraicTopology.Support.NeighborhoodPairImage

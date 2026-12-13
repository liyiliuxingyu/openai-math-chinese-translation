/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification

namespace OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen

open _root_.AlgebraicGeometry

/-!
# 限制闭浸入的源概形并保持闭性

给定闭浸入 `i : Y ⟶ X` 和开集 `A ⊆ Y`，从目标中删去 `i(Y \ A)`。
从 `A` 到所得开集的映射是闭映射，且其像
恰为原像集在该开集上的限制。这样，即使光滑源概形的局部维数
随点变化，也可以在各个维数固定的开集上分别处理。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable {X Y : Scheme} (i : Y ⟶ X) [IsClosedImmersion i] (A : Y.Opens)

/-- 设 `i : Y → X` 为概形的闭浸入，`A ⊆ Y` 为开集。这里给出开子集 `X \
i(Y \ A)`。它在 `Y` 中的逆像为 `A`，且 `A` 的像在该开子集中是闭的。 -/
def closedImmersionSourceOpenTarget : X.Opens :=
  ⟨(i '' (A : Set Y)ᶜ)ᶜ, (i.isClosedEmbedding.isClosedMap _ A.isOpen.isClosed_compl).isOpen_compl⟩

theorem closedImmersionSourceOpenTarget_preimage :
    i ⁻¹' (closedImmersionSourceOpenTarget i A : Set X) = (A : Set Y) := by
  change i ⁻¹' (i '' (A : Set Y)ᶜ)ᶜ = (A : Set Y)
  rw [Set.preimage_compl, Set.preimage_image_eq _ i.isClosedEmbedding.injective,
    compl_compl]

/-- 设 `i : Y → X` 为概形的闭浸入，`A ⊆ Y` 为开集。这里给出限制后的
态射 `A → X \ i(Y \ A)`，其构造是先将 `A` 的包含映射与 `i` 依次复合，再使复合映射
经由 `X` 的上述开子概形分解。 -/
def closedImmersionSourceOpenLift : (A : Scheme) ⟶ (closedImmersionSourceOpenTarget i A : Scheme) :=
  IsOpenImmersion.lift (closedImmersionSourceOpenTarget i A).ι (A.ι ≫ i) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    change a.1 ∈ i ⁻¹' (closedImmersionSourceOpenTarget i A : Set X)
    rw [closedImmersionSourceOpenTarget_preimage]
    exact a.2)

@[reassoc (attr := simp)]
theorem closedImmersionSourceOpenLift_ι :
    closedImmersionSourceOpenLift i A ≫ (closedImmersionSourceOpenTarget i A).ι = A.ι ≫ i :=
  IsOpenImmersion.lift_fac _ _ _

/-- 在目标开集中，限制后的像与原闭支集在该开集内的部分一致。 -/
theorem range_closedImmersionSourceOpenLift :
    Set.range (closedImmersionSourceOpenLift i A) =
      (closedImmersionSourceOpenTarget i A).ι ⁻¹' Set.range i := by
  have hf (a : A) :
      (closedImmersionSourceOpenTarget i A).ι (closedImmersionSourceOpenLift i A a) = i a.1 :=
    congrArg (fun f => f a) (closedImmersionSourceOpenLift_ι i A)
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1, (hf a).symm⟩
  · rintro ⟨a, ha⟩
    have haA : a ∈ A := by
      change a ∈ (A : Set Y)
      rw [← closedImmersionSourceOpenTarget_preimage i A]
      change i a ∈ (closedImmersionSourceOpenTarget i A : Set X)
      exact ha ▸ y.2
    refine ⟨⟨a, haA⟩, (closedImmersionSourceOpenTarget i A).ι.isOpenEmbedding.injective ?_⟩
    exact (hf ⟨a, haA⟩).trans ha

/-- 按这种方式限制源概形仍得到闭浸入。 -/
instance closedImmersionSourceOpenLift_isClosedImmersion :
    IsClosedImmersion (closedImmersionSourceOpenLift i A) := by
  have : IsPreimmersion (closedImmersionSourceOpenLift i A ≫
      (closedImmersionSourceOpenTarget i A).ι) := by
    rw [closedImmersionSourceOpenLift_ι]
    infer_instance
  let : IsPreimmersion (closedImmersionSourceOpenLift i A) :=
    .of_comp (closedImmersionSourceOpenLift i A) (closedImmersionSourceOpenTarget i A).ι
  apply IsClosedImmersion.of_isPreimmersion
  rw [range_closedImmersionSourceOpenLift]
  exact i.isClosedEmbedding.isClosed_range.preimage
    (closedImmersionSourceOpenTarget i A).ι.continuous

end

end

end OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen

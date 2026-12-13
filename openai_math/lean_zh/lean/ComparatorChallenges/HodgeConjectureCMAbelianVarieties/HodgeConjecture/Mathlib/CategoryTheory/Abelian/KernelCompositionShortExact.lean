/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

namespace OAI.CategoryTheory.Abelian.KernelCompositionShortExact

open _root_.CategoryTheory

/-!
# 首个态射为满态射时复合态射所给出的核的短正合列

给定 `A → B → C`，若 `f` 是满态射，则限制到各核上得到
 `0 → ker f → ker (f ≫ g) → ker g → 0`。
各映射为核间的诱导映射，并保留了由核的包含映射确定的规范化方式。
-/

noncomputable section

open _root_.OAI.CategoryTheory.Abelian.KernelCompositionShortExact Limits

section

variable {C : Type*} [Category* C] [Abelian C]
  {A B D : C} (f : A ⟶ B) (g : B ⟶ D)

/-- 一对可复合态射的三个核构成的典范序列。 -/
abbrev kernelCompositionShortComplex : ShortComplex C :=
  (kernelCokernelCompSequence.snakeInput f g).L₀

/-- 中间项处的正合性无须假设两个映射中的任何一个为满态射。 -/
lemma kernelCompositionShortComplex_exact :
    (kernelCompositionShortComplex f g).Exact :=
  (kernelCokernelCompSequence.snakeInput f g).L₀_exact

/-- 若第一映射是满射，则最后一个核中的每个元素均可提升到中间的核。 -/
lemma kernelCompositionShortComplex_shortExact [Epi f] :
    (kernelCompositionShortComplex f g).ShortExact where
  exact := kernelCompositionShortComplex_exact f g
  mono_f := by
    dsimp [kernelCompositionShortComplex, kernelCokernelCompSequence.snakeInput]
    infer_instance
  epi_g := by
    have h := (kernelCokernelCompSequence_exact f g).exact 1
    apply h.epi_f
    change kernelCokernelCompSequence.δ f g = 0
    rw [kernelCokernelCompSequence.δ_fac]
    have hπ : cokernel.π f = 0 := (cancel_epi f).1 (by simp)
    simp [hπ]

variable (k : A ⟶ D) (hk : f ≫ g = k)

/-- 设 `f : A → B` 和 `g : B → D` 是阿贝尔范畴中的态射，且 `k : A → D` 满足
`k = g ∘ f`。这里给出序列 `ker(f) → ker(k) → ker(g)`。第一映射由
`A` 的恒等态射诱导，第二映射由 `f` 诱导。两者的复合为零。 -/
def kernelFactorizationShortComplex : ShortComplex C where
  X₁ := kernel f
  X₂ := kernel k
  X₃ := kernel g
  f := kernel.map f k (𝟙 A) g (by simpa using hk)
  g := kernel.map k g f (𝟙 D) (by simpa using hk.symm)
  zero := by
    apply (cancel_mono (kernel.ι g)).1
    simp

/-- 设 `f : A → B` 和 `g : B → D` 是阿贝尔范畴中的态射，且 `k : A → D` 满足
`k = g ∘ f`。这个同构将序列 `ker(f) → ker(g ∘ f) → ker(g)` 与
`ker(f) → ker(k) → ker(g)` 等同起来。在两端项上它是恒等映射，在中间项上则是
由态射相等所诱导的典范等同。 -/
def kernelCompositionFactorizationIso :
    kernelCompositionShortComplex f g ≅ kernelFactorizationShortComplex f g k hk :=
  ShortComplex.isoMk (Iso.refl _) (kernelIsoOfEq hk) (Iso.refl _)
    (by
      apply (cancel_mono (kernel.ι k)).1
      simp [kernelCompositionShortComplex, kernelFactorizationShortComplex,
        kernelCokernelCompSequence.snakeInput])
    (by
      apply (cancel_mono (kernel.ι g)).1
      simp [kernelCompositionShortComplex, kernelFactorizationShortComplex,
        kernelCokernelCompSequence.snakeInput])

lemma kernelFactorizationShortComplex_shortExact [Epi f] :
    (kernelFactorizationShortComplex f g k hk).ShortExact :=
  ShortComplex.shortExact_of_iso (kernelCompositionFactorizationIso f g k hk)
    (kernelCompositionShortComplex_shortExact f g)

variable {E : Type*} [Category* E] [Abelian E]
  (F : C ⥤ E) [F.Additive] [PreservesLimitsOfShape WalkingParallelPair F]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 设 `f : A → B` 和 `g : B → D` 是阿贝尔范畴中的态射，且 `k : A → D` 满足
`k = g ∘ f`。给定阿贝尔范畴之间保持核的加性函子 `F`，
利用典范的核比较同构，将 `F` 作用于 `ker(f) → ker(k) → ker(g)` 所得的像与 `ker(F(f)) → ker(F(k)) →
ker(F(g))` 等同起来。 -/
def kernelFactorizationShortComplexMapIso :
    (kernelFactorizationShortComplex f g k hk).map F ≅
      kernelFactorizationShortComplex (F.map f) (F.map g) (F.map k)
        (by rw [← F.map_comp, hk]) :=
  ShortComplex.isoMk (PreservesKernel.iso F f) (PreservesKernel.iso F k)
    (PreservesKernel.iso F g)
    (by
      apply (cancel_mono (kernel.ι (F.map k))).1
      dsimp [kernelFactorizationShortComplex]
      simp only [Category.assoc, kernel.map, kernel.lift_ι, PreservesKernel.iso_hom,
        kernelComparison_comp_ι, Category.comp_id, ← F.map_comp])
    (by
      apply (cancel_mono (kernel.ι (F.map g))).1
      dsimp [kernelFactorizationShortComplex]
      simp only [Category.assoc, kernel.map, kernel.lift_ι, PreservesKernel.iso_hom,
        kernelComparison_comp_ι_assoc, kernelComparison_comp_ι, ← F.map_comp])

/-- 对于这个特定的短正合列，只要第一个限制映射的像为满态射，
保持核的函子就保持该短正合列。 -/
lemma kernelFactorizationShortComplex_map_shortExact [Epi (F.map f)] :
    ((kernelFactorizationShortComplex f g k hk).map F).ShortExact :=
  ShortComplex.shortExact_of_iso (kernelFactorizationShortComplexMapIso f g k hk F).symm
    (kernelFactorizationShortComplex_shortExact (F.map f) (F.map g) (F.map k) _)

end

end

end OAI.CategoryTheory.Abelian.KernelCompositionShortExact

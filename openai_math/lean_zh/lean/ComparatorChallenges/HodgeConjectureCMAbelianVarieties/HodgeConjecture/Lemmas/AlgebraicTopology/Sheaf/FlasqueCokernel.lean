/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueBoundedBelow
import Mathlib.CategoryTheory.Abelian.Exact

namespace OAI.AlgebraicTopology.Sheaf.FlasqueCokernel

open _root_.TopCat
open _root_.TopCat.Sheaf
open _root_.TopCat.Sheaf.IsFlasque

/-!
# 对源和核均为松层的映射保持余核

从层到预层的遗忘函子一般并不正合。若一个映射的源和
核均为松层，则其像也是松层，且相应的两个短正合列
在每个开集上取截面后仍然正合。因此，遗忘函子
保持该映射的余核。这里对单个映射施加局部假设，
没有为整个遗忘函子虚设正合性实例。
-/

noncomputable section

open _root_.CategoryTheory Limits Opposite _root_.TopologicalSpace

universe u

section
namespace TopCat
open _root_.TopCat
namespace IsFlasque
open _root_.TopCat
open _root_.TopCat.Sheaf.IsFlasque

variable {X : TopCat.{u}}

/-- 首项为松层的短正合列视为预层序列后仍然短正合。
借助松层提升定理，在各开集的截面上证明满射性。 -/
lemma shortExact_map_forget {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS : S.ShortExact) [S.X₁.IsFlasque] :
    (S.map (TopCat.Sheaf.forget AddCommGrpCat.{u} X)).ShortExact := by
  let F := TopCat.Sheaf.forget AddCommGrpCat.{u} X
  have hleft := ((Functor.preservesFiniteLimits_tfae F).out 4 2).mp
    (inferInstance : PreservesFiniteLimits F)
  have he : (S.map F).Exact ∧ Mono (S.map F).f := hleft S ⟨hS.exact, hS.mono_f⟩
  have hg : Epi (F.map S.g) := by
    have : ∀ U, Epi ((F.map S.g).app U) := fun U =>
      epi_of_shortExact (U := U.unop) hS
    exact NatTrans.epi_of_epi_app _
  exact { exact := he.1, mono_f := he.2, epi_g := hg }

variable {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B)

/-- 设 `f : F → G` 为拓扑空间 `X` 上的阿贝尔群层态射。这里给出
序列 `ker(f) → F → im(f)`，其中两个映射分别为核的包含映射和到像的典范映射。
复合映射为零。 -/
def kernelImageShortComplex : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) (by
    rw [← cancel_mono (Abelian.image.ι f), zero_comp, Category.assoc,
      Abelian.image.fac, kernel.condition])

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 核、源和像构成短正合列。 -/
lemma kernelImageShortComplex_shortExact : (kernelImageShortComplex f).ShortExact := by
  let T := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  let φ : kernelImageShortComplex f ⟶ T :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := Abelian.image.ι f
      comm₁₂ := by simp [kernelImageShortComplex, T]
      comm₂₃ := by simp [kernelImageShortComplex, T] }
  have he : (kernelImageShortComplex f).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (ShortComplex.kernelSequence_exact f)
  exact { exact := he
          mono_f := by dsimp [kernelImageShortComplex]; infer_instance
          epi_g := by dsimp [kernelImageShortComplex]; infer_instance }

/-- 设 `f : F → G` 为拓扑空间 `X` 上的阿贝尔群层态射。这里给出
序列 `im(f) → G → coker(f)`，其中两个映射分别为像的包含映射和到余核的投影。
复合映射为零。 -/
def imageCokernelShortComplex : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
    (Abelian.image_ι_comp_eq_zero (cokernel.condition f))

lemma imageCokernelShortComplex_shortExact : (imageCokernelShortComplex f).ShortExact := by
  have he := (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).exact_iff_exact_image_ι
  exact { exact := he.mp (ShortComplex.cokernelSequence_exact f)
          mono_f := by dsimp [imageCokernelShortComplex]; infer_instance
          epi_g := by dsimp [imageCokernelShortComplex]; infer_instance }

/-- 若源和核均为松层，则像也是松层。 -/
lemma image_isFlasque [A.IsFlasque] [(kernel f).IsFlasque] : (Abelian.image f).IsFlasque := by
  let : (kernelImageShortComplex f).X₁.IsFlasque := inferInstanceAs ((kernel f).IsFlasque)
  let : (kernelImageShortComplex f).X₂.IsFlasque := inferInstanceAs A.IsFlasque
  exact of_shortExact_of_isFlasque₁₂ (kernelImageShortComplex_shortExact f)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 对于源和核均为松层的映射，遗忘函子保持其余核。 -/
lemma forget_preservesCokernel [A.IsFlasque] [(kernel f).IsFlasque] :
    PreservesColimit (parallelPair f 0) (TopCat.Sheaf.forget AddCommGrpCat.{u} X) := by
  let F := TopCat.Sheaf.forget AddCommGrpCat.{u} X
  let := image_isFlasque f
  let : (kernelImageShortComplex f).X₁.IsFlasque := inferInstanceAs ((kernel f).IsFlasque)
  let : (imageCokernelShortComplex f).X₁.IsFlasque := inferInstanceAs ((Abelian.image f).IsFlasque)
  have h1 := shortExact_map_forget (kernelImageShortComplex_shortExact f)
  have h2 := shortExact_map_forget (imageCokernelShortComplex_shortExact f)
  let T := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  let φ : T.map F ⟶ (imageCokernelShortComplex f).map F :=
    { τ₁ := F.map (Abelian.factorThruImage f)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        dsimp [T, imageCokernelShortComplex]
        rw [Category.comp_id, ← F.map_comp, Abelian.image.fac]
      comm₂₃ := by simp [T, imageCokernelShortComplex] }
  let : Epi φ.τ₁ := h1.epi_g
  have he : (T.map F).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h2.exact
  let : Epi (T.map F).g := h2.epi_g
  exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
    ((isColimitMapCoconeCoforkEquiv' F (cokernel.condition f)).symm he.gIsCokernel)

end IsFlasque
end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.FlasqueCokernel

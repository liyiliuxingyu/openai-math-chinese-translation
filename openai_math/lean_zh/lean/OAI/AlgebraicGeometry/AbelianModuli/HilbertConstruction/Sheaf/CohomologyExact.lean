/-
源自 AINTLIB
  projects/ModularCurves/ModularCurves/ForMathlib/SheafCohomologyExact.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 上同调的正合性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CohomologyExact.SheafCohomologyExact

/-!
# 层上同调中的正合列

本文件包含 Mathlib PR #36218 中无须设置选项的核心内容。
对加性层的短正合列，这里构造连接态射和相应长正合列中的
六项片段，同时给出逐元素表述的
正合性引理。

这是在 Apache 2.0 许可下保留原始源码的移植，源自 AINTLIB 的
`ForMathlib/SheafCohomologyExact.lean`。
-/

open _root_.CategoryTheory Abelian _root_.AddCommGrpCat

universe w' w v u

open _root_.CategoryTheory.Sheaf _root_.CategoryTheory.Sheaf.H

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

variable {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)
  (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)

namespace Cohomology

/-- 层上同调长正合列中的
连接同态。 -/
noncomputable def δ : H S.X₃ n₀ →+ H S.X₁ n₁ :=
  hS.extClass.postcomp _ h

variable {S₁ S₂ : ShortComplex (Sheaf J AddCommGrpCat.{w})}
  (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂)

/-- 连接同态的自然性。 -/
theorem δ_naturality (x : H S₁.X₃ n₀) :
    δ h₂ n₀ n₁ h (map f.τ₃ n₀ x) = map f.τ₁ n₁ (δ h₁ n₀ n₁ h x) := by
  delta δ H map
  simp [ShortComplex.ShortExact.extClass_naturality h₁ h₂ f]

/-- 层上同调长正合列的一个六项片段。 -/
noncomputable abbrev longSequence (h : n₀ + 1 = n₁ := by omega) :
    ComposableArrows AddCommGrpCat.{w'} 5 :=
  ComposableArrows.mk₅
    (ofHom (map S.f n₀))
    (ofHom (map S.g n₀))
    (ofHom (δ hS n₀ n₁ h))
    (ofHom (map S.f n₁))
    (ofHom (map S.g n₁))

/-- 层上同调六项片段的正合性。 -/
theorem longSequence_exact : (longSequence hS n₀ n₁ h).Exact :=
  Ext.covariantSequence_exact _ hS n₀ n₁ h

/-- 连接映射后接下一个上同调映射，所得复合为零。 -/
lemma longSequence_comp_zero₁ (x : H S.X₃ n₀) :
    map S.f n₁ (δ hS n₀ n₁ h x) = 0 := by
  change (x.comp hS.extClass h).comp (Ext.mk₀ S.f) (add_zero n₁) = 0
  simp only [Ext.comp_assoc_of_third_deg_zero,
    ShortComplex.ShortExact.extClass_comp, Ext.comp_zero]

/-- 前一个上同调映射后接连接映射，所得复合为零。 -/
lemma longSequence_comp_zero₃ (x : H S.X₂ n₀) :
    δ hS n₀ n₁ h (map S.g n₀ x) = 0 := by
  change (x.comp (Ext.mk₀ S.g) (add_zero n₀)).comp hS.extClass h = 0
  simp only [Ext.comp_assoc_of_second_deg_zero,
    ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

/-- 由短复形诱导的相邻上同调映射复合为零。 -/
lemma longSequence_comp_zero₂ (n : ℕ) (x : H S.X₁ n) :
    map S.g n (map S.f n x) = 0 := by
  simp only [map_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ShortComplex.zero, Ext.mk₀_zero, Ext.comp_zero]

include hS in
/-- 在固定次数上，中间层处逐元素表述的正合性。 -/
lemma longSequence_exact₂_explicit (n : ℕ) (x₂ : H S.X₂ n) (hx₂ : map S.g n x₂ = 0) :
    ∃ x₁ : H S.X₁ n, map S.f n x₁ = x₂ :=
  Ext.covariant_sequence_exact₂ _ hS _ hx₂

include hS in
/-- 在短正合列中，若两端同一次数的上同调消失，则中间项
这一次数的上同调也消失。 -/
lemma subsingleton_H_X₂_of_shortExact (n : ℕ)
    (hleft : Subsingleton (H S.X₁ n))
    (hright : Subsingleton (H S.X₃ n)) :
    Subsingleton (H S.X₂ n) := by
  let : Subsingleton (H S.X₁ n) := hleft
  let : Subsingleton (H S.X₃ n) := hright
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨x₁, hx₁⟩ := longSequence_exact₂_explicit hS n x (Subsingleton.elim _ _)
  rw [Subsingleton.elim x₁ 0, map_zero] at hx₁
  exact hx₁.symm

/-- 连接同态之前逐元素表述的正合性。 -/
lemma longSequence_exact₃_explicit (x₃ : H S.X₃ n₀) (hx₃ : δ hS n₀ n₁ h x₃ = 0) :
    ∃ x₂ : H S.X₂ n₀, map S.g n₀ x₂ = x₃ :=
  Ext.covariant_sequence_exact₃ _ _ _ h hx₃

/-- 连接同态之后逐元素表述的正合性。 -/
lemma longSequence_exact₁_explicit (x₁ : H S.X₁ n₁) (hx₁ : map S.f n₁ x₁ = 0) :
    ∃ x₃ : H S.X₃ n₀, δ hS n₀ n₁ h x₃ = x₁ :=
  Ext.covariant_sequence_exact₁ _ _ _ hx₁ h

include hS in
/-- 在短正合列中，若右端项的 `H^q` 和
中间项的 `H^(q+1)` 都消失，则左端项的 `H^(q+1)`
也消失。 -/
lemma subsingleton_H_X₁_succ_of_shortExact (q : ℕ)
    (hright : Subsingleton (H S.X₃ q))
    (hmiddle : Subsingleton (H S.X₂ (q + 1))) :
    Subsingleton (H S.X₁ (q + 1)) := by
  let : Subsingleton (H S.X₃ q) := hright
  let : Subsingleton (H S.X₂ (q + 1)) := hmiddle
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨x₃, hx₃⟩ := longSequence_exact₁_explicit
    hS q (q + 1) rfl x (Subsingleton.elim _ _)
  rw [Subsingleton.elim x₃ 0, map_zero] at hx₃
  exact hx₃.symm

include hS in
/-- 在短正合列中，若从中间项到右端项的 `H^q` 上的映射
为满射，且中间项的 `H^(q+1)` 消失，则
左端项的 `H^(q+1)` 也消失。 -/
lemma subsingleton_H_X₁_succ_of_shortExact_of_surjective (q : ℕ)
    (hsurj : Function.Surjective (map S.g q))
    (hmiddle : Subsingleton (H S.X₂ (q + 1))) :
    Subsingleton (H S.X₁ (q + 1)) := by
  let : Subsingleton (H S.X₂ (q + 1)) := hmiddle
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨x₃, hx₃⟩ := longSequence_exact₁_explicit
    hS q (q + 1) rfl x (Subsingleton.elim _ _)
  obtain ⟨x₂, hx₂⟩ := hsurj x₃
  rw [← hx₃, ← hx₂, longSequence_comp_zero₃]

variable {T : C} (hT : Limits.IsTerminal T)

open Opposite

include hS hT in
/-- 用终对象上的截面表述中间层处的
零次正合性。 -/
lemma longSequence_equiv₀_exact₂ (x₂ : S.X₂.obj.obj (op T))
    (hx₂ : S.g.hom.app (op T) x₂ = 0) :
    ∃ x₁ : S.X₁.obj.obj (op T), S.f.hom.app (op T) x₁ = x₂ := by
  let y₂ := (equiv₀ S.X₂ hT).symm x₂
  have hy₂ : map S.g 0 y₂ = 0 := by
    rw [equiv₀_symm_naturality, hx₂]
    exact map_zero _
  obtain ⟨y₁, hy₁⟩ := longSequence_exact₂_explicit hS 0 y₂ hy₂
  refine ⟨equiv₀ S.X₁ hT y₁, ?_⟩
  rw [equiv₀_naturality, hy₁]
  simp [y₂]

/-- 用终对象上的截面表述零次正合性。 -/
lemma longSequence_equiv₀_exact₃ (x₃ : S.X₃.obj.obj (op T))
    (hx₃ : δ hS 0 1 rfl ((equiv₀ S.X₃ hT).symm x₃) = 0) :
    ∃ x₂ : S.X₂.obj.obj (op T), S.g.hom.app (op T) x₂ = x₃ := by
  obtain ⟨x₂, hx₂⟩ := longSequence_exact₃_explicit hS 0 1 rfl
    ((equiv₀ S.X₃ hT).symm x₃) hx₃
  exact ⟨equiv₀ S.X₂ hT x₂, by simp [equiv₀_naturality, hx₂]⟩

include hS hT in
/-- 若第一个层的 `H¹` 消失，则终对象上的
截面映射为满射。 -/
lemma longSequence_surjective_of_subsingleton_H
    [Subsingleton (S.X₁.H 1)] :
    Function.Surjective (S.g.hom.app (op T)) :=
  fun x₃ ↦ longSequence_equiv₀_exact₃ hS hT x₃
    (Subsingleton.elim _ _)

end Cohomology

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CohomologyExact.SheafCohomologyExact

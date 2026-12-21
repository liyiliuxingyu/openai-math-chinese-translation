import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.CategoryHasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # Ext 的维数移位 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.ExtDimensionShift

/-!

# 维数移位

-/

/- 为 HilbertConstruction 所作的局部适配，采用默认的精化设置。 -/

universe v u

variable {R : Type u} [Ring R]

variable {M : Type v} [AddCommGroup M] [Module R M] {N : Type v} [AddCommGroup N] [Module R N]

open _root_.CategoryTheory Abelian

/-- 标准短复形 `0 → N → P → M → 0`，其中 `P= R^{⊕M}` 是自由模。 -/
noncomputable abbrev ModuleCat.projectiveShortComplex [Small.{v} R] (M : ModuleCat.{v} R) :
    ShortComplex (ModuleCat.{v} R) :=
  let e : Module.Basis M R (M →₀ Shrink.{v} R) :=
    ⟨Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} R R)⟩
  (e.constr ℕ id).shortComplexKer

theorem ModuleCat.shortExact_projectiveShortComplex [Small.{v} R] (M : ModuleCat.{v} R) :
    (ExtDimensionShift.ModuleCat.projectiveShortComplex M).ShortExact := by
  apply LinearMap.shortExact_shortComplexKer
  refine fun m ↦ ⟨Finsupp.single m 1, ?_⟩
  simp [Module.Basis.constr_apply]

instance [Small.{v} R] (M : ModuleCat.{v} R) : Module.Free R (ExtDimensionShift.ModuleCat.projectiveShortComplex M).X₂ :=
  Module.Free.finsupp R _ _

/-- 若短正合列的中间项为射影模，则 `Ext` 的反变长正合列中的
连接映射为满射。 -/
theorem precomp_extClass_surjective_of_projective_X₂ [Small.{v} R]
    (M : ModuleCat.{v} R) {S : ShortComplex (ModuleCat.{v} R)} (h : S.ShortExact) (n : ℕ)
    [Projective S.X₂] : Function.Surjective (h.extClass.precomp M (add_comm 1 n)) :=
  fun x ↦ Ext.contravariant_sequence_exact₃ h M x (Ext.eq_zero_of_projective _) (add_comm 1 n)

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.ExtDimensionShift

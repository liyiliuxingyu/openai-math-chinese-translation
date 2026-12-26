import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cochain.OppositeComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 投射性的基础 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveBasic.CochainComplex

open _root_.CochainComplex

/-!
# K-投射上链复形

我们在阿贝尔范畴中定义 K-投射上链复形，
并证明由投射对象组成的上有界复形是 K-投射的。

## 待办（@joelriou）
* 提供利用投射分解计算 `Ext` 群的接口

## 参考文献
* [N. Spaltenstein, *Resolutions of unbounded complexes*（《无界复形的解消》）][spaltenstein1998]

-/

/- 针对 HilbertConstruction 的局部改写，采用默认的精化设置。 -/

open _root_.CategoryTheory Limits Preadditive Opposite

variable {C : Type*} [Category* C] [Abelian C]

-- 待办（@joelriou）证明此定义等价于
-- Spaltenstein 的原定义，即每当 `L`
-- 无环时，`HomComplex K L` 也无环。（下述条件
-- 等价于 `HomComplex K L` 在次数
-- `0` 处无环，而一般情形可由平移 `L` 得到。）
/-- 称上链复形 `K` 为 K-投射的，是指每个态射 `K ⟶ L`
在 `L` 无环时都与零同伦。 -/
class IsKProjective (K : CochainComplex C ℤ) : Prop where
  nonempty_homotopy_zero {L : CochainComplex C ℤ} (f : K ⟶ L) :
    L.Acyclic → Nonempty (Homotopy f 0)

/-- 对从 K-投射上链复形到无环上链复形的态射，
选定一个从该态射到零的同伦。 -/
noncomputable irreducible_def IsKProjective.homotopyZero
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hL : L.Acyclic) [IsKProjective K] :
    Homotopy f 0 :=
  (IsKProjective.nonempty_homotopy_zero f hL).some

lemma isKProjective_iff_leftOrthogonal (K : CochainComplex C ℤ) :
    IsKProjective K ↔
      (HomotopyCategory.subcategoryAcyclic C).leftOrthogonal
        ((HomotopyCategory.quotient _ _).obj K) := by
  refine ⟨fun _ L f hL ↦ ?_,
      fun hK ↦ ⟨fun {L} f hL ↦ ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩⟩
  · obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hL
    rw [HomotopyCategory.eq_of_homotopy f 0 (IsKProjective.homotopyZero f hL), Functor.map_zero]
  · rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hL
    rw [hK ((HomotopyCategory.quotient _ _).map f) hL, Functor.map_zero]

lemma IsKProjective.leftOrthogonal (K : CochainComplex C ℤ) [IsKProjective K] :
    (HomotopyCategory.subcategoryAcyclic C).leftOrthogonal
        ((HomotopyCategory.quotient _ _).obj K) := by
  rwa [← isKProjective_iff_leftOrthogonal]

lemma isKProjective_of_op {K : CochainComplex C ℤ}
    (hK : IsKInjective ((Cochain.OppositeComparison.CochainComplex.opEquivalence C).functor.obj (op K))) :
    IsKProjective K where
  nonempty_homotopy_zero {L} f hL :=
    ⟨Cochain.OppositeComparison.CochainComplex.homotopyUnop ((IsKInjective.homotopyZero
      ((Cochain.OppositeComparison.CochainComplex.opEquivalence C).functor.map f.op) (Cochain.OppositeComparison.CochainComplex.acyclic_op hL)).trans
        (.ofEq (by simp)))⟩

attribute [local simp] Cochain.OppositeComparison.CochainComplex.opEquivalence Cochain.OppositeComparison.ChainComplex.cochainComplexEquivalence in
open _root_.CochainComplex.HomComplex.Cochain.InductionUp in
lemma isKProjective_of_projective (K : CochainComplex C ℤ) (d : ℤ)
    [K.IsStrictlyLE d] [∀ (n : ℤ), Projective (K.X n)] :
    IsKProjective K := by
  let L := ((Cochain.OppositeComparison.CochainComplex.opEquivalence C).functor.obj (op K))
  have (n : ℤ) : Injective (L.X n) := by
    change Injective (op (K.X (-n)))
    infer_instance
  have : L.IsStrictlyGE (-d) := by
    rw [isStrictlyGE_iff]
    intro i hi
    change IsZero (op (K.X (-i)))
    exact (K.isZero_of_isStrictlyLE d (-i) (by omega)).op
  exact isKProjective_of_op (isKInjective_of_injective L (-d))

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveBasic.CochainComplex

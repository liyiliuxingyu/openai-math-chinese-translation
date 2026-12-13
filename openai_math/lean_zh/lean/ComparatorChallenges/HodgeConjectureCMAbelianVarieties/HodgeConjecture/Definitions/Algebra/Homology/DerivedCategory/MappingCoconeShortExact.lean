/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

namespace OAI.Algebra.Homology.MappingCoconeShortExact

open _root_.CochainComplex

/-!
# 短正合列的典范同伦纤维比较

给定 `0 → A → B → C → 0`，本文件构造典范拟同构
`A → mappingCocone (B → C)`。其归一化由包含映射 `A → B` 给出。
证明使用了显式的映射锥旋转同伦等价，以及
从 `A → B` 的映射锥到 `C` 的典范拟同构。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open _root_.HomologicalComplex

namespace CochainComplex
open _root_.CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

namespace mappingCocone
open _root_.CochainComplex
open _root_.CochainComplex.mappingCocone

variable (S : ShortComplex (CochainComplex C ℤ))

/-- 设 `A → B → C` 为阿贝尔范畴中以整数为指标的上链复形序列，且
两映射的复合为零。这里给出典范映射 `A[1] → Cone(B → C)`，它由第一个映射 `A →
B` 与取值于 `C` 的零分量构成。当该序列为短正合列时，此映射是
拟同构。 -/
def shiftedLiftShortComplex : S.X₁⟦(1 : ℤ)⟧ ⟶ mappingCone S.g :=
  (mappingCone.rotateHomotopyEquiv S.f).hom ≫
    mappingCone.map (mappingCone.inr S.f) S.g (𝟙 _)
      (mappingCone.descShortComplex S) (by simp)

end mappingCocone

end CochainComplex

end

end OAI.Algebra.Homology.MappingCoconeShortExact

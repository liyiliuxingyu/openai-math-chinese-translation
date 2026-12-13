/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainOpenRestriction
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction

namespace OAI.AlgebraicTopology.Singular.SheafCochainOpenSections

/-! # 用奇异上链计算任意开集上的层化上链 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

section
section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- 设 `R` 为交换环，`X` 为拓扑空间，`V ⊆ X` 为开集。这里给出阿贝尔群复形
`C^*(V; R)`，其 `n` 次元素是定义在 `V` 的奇异
`n`-链上的 `R`-线性函数，其微分为边界算子的对偶。 -/
def openRawSingularCochainComplex (V : Opens X) : CochainComplex AddCommGrpCat ℕ :=
  (((evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op V)).mapHomologicalComplex (.up ℕ)).obj
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex R X)

/-- 设 `R` 为交换环，`X` 为拓扑空间，`V ⊆ X` 为开集。这里给出在 `X` 上
将 `U ↦ C^n(U; R)` 层化后所得各层在 `V` 上的截面复形。
微分由奇异上边界算子诱导。 -/
def openSingularCochainSheafComplex (V : Opens X) : CochainComplex AddCommGrpCat ℕ :=
  ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex (.up ℕ)).obj
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex R X)

/-- 设 `R` 为交换环，`X` 为拓扑空间，`V ⊆ X` 为开集。此复形映射将
`V` 上的每条奇异上链送至它在 `U ↦ C^n(U;
R)` 的层化中所代表的截面。该映射与上边界算子可交换。 -/
def openRawToSingularCochainSheafComplex (V : Opens X) :
    openRawSingularCochainComplex R X V ⟶ openSingularCochainSheafComplex R X V :=
  (((evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op V)).mapHomologicalComplex (.up ℕ)).map
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafificationUnit R X)

/-- 设 `R` 为交换环，`W ⊆ V` 为拓扑空间 `X` 的开子集。映射
`C^*(V; R) → C^*(W; R)` 将奇异上链限制到像包含于 `W` 的单纯形上。 -/
def openRawSingularRestriction {V W : Opens X} (i : W ⟶ V) :
    openRawSingularCochainComplex R X V ⟶ openRawSingularCochainComplex R X W :=
  (NatTrans.mapHomologicalComplex
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat).map i.op) (.up ℕ)).app
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex R X)

/-- 设 `R` 为交换环，`W ⊆ V` 为拓扑空间 `X` 的开子集。此映射在
每个非负次数上将层化后的奇异上链复形的截面
从 `V` 限制到 `W`。 -/
def openSingularSheafRestriction {V W : Opens X} (i : W ⟶ V) :
    openSingularCochainSheafComplex R X V ⟶ openSingularCochainSheafComplex R X W :=
  (NatTrans.mapHomologicalComplex
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat).map i.op) (.up ℕ)).app
      (((TopCat.Sheaf.forget AddCommGrpCat X).mapHomologicalComplex (.up ℕ)).obj
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex R X))

end
end

end

end OAI.AlgebraicTopology.Singular.SheafCochainOpenSections

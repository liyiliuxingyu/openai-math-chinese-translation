/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportedSingularModel
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
import HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularSectionCohomology

namespace OAI.AlgebraicGeometry.Cycle.TransportCohomologySheaf

open _root_.AlgebraicGeometry

/-!
# 光滑闭支撑集情形下上同调层的集中性

对环境空间上固定的有理常值层内射解消，逐次取刻画带支撑截面的核，得到此复形。
利用奇异分解和限制映射的锥所给出的映射，将该复形在开集上的截面复形的同调
与相对奇异上同调进行比较。再用共尾的法向邻域，证明在茎和层两个层面，
上同调都集中在复余维数的两倍这一次数上。至于将唯一可能非零的
上同调层与支撑集上的有理常值层等同起来，则留待后续文件处理。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Topology _root_.TopologicalSpace Opposite

section
namespace ComplexPoint

open _root_.OAI.AlgebraicTopology.Singular

variable (X : Over (Spec ↧ℂ))
  [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom]

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`S` 为其解析空间
`X(ℂ)` 的闭子集。对选定的内射解消 `ℚ → I^•`，此复形在每个次数上
都是 `I^n` 中由在 `S` 之外为零的截面构成的子层。它的微分由
`I^•` 的微分诱导，且该复形表示支撑于 `S` 的截面的导出层。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportInjectiveComplex (S : Closeds (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))) ℤ :=
  -- `RΓ_S(ℚ)` 由 `X(ℂ)` 上 `ℚ` 的内射解消中支撑于 `S` 的各子层构成。
  ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside
    -- `X(ℂ)`.
    (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
    -- 开集 `X(ℂ) \ S`。支撑于该开集之外的截面就是支撑于 `S` 的截面。
    S.compl).mapHomologicalComplex ℤᵘᵖ).obj
      -- 内射解消 `I^•` 对应于有理数常值层 `ℚ`，定义在 `X(ℂ)` 上。
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.ambientRationalInjectiveComplex X)

instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportInjectiveComplex_isStrictlyGE (S : Closeds (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportInjectiveComplex X S).IsStrictlyGE 0 := by
  dsimp [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportInjectiveComplex]
  infer_instance

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.TransportCohomologySheaf

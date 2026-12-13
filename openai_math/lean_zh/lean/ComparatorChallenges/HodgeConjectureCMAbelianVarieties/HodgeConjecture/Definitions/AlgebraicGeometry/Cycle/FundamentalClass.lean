/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.WithSupport
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.SupportExtension
import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Component.SmoothSupportCoclassSection
import HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularCohomologySheafComparison

namespace OAI.AlgebraicGeometry.Cycle.FundamentalClass

open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
open scoped OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular
open scoped OAI.AlgebraicGeometry.Cohomology.WithSupport.ComplexPoint

open _root_.AlgebraicGeometry

/-!
# 任意余维的层上同调循环类

将分支的光滑点集上由法向坐标图给出的精确归一化上同调类传递到
带支撑的上同调层。再利用最低次数的纯性及跨越奇异边界的
唯一延拓，在原环境代数簇上得到带支撑的上同调类。遗忘其支撑，
即得通常的有理系数上同调中的类。

相应的 Borel–Moore 基本类通过环境空间上链层的复定向
对偶性得到。与紧化选择无关及在有理等价下不变
是另外两个命题。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite
open _root_.OAI.AlgebraicTopology.Singular

section
namespace ComplexPoint

variable (X : Over (Spec ↧ℂ))
  [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom]

local instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSheafClassAnalyticTopology :
    TopologicalSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`S ⊆ X(ℂ)` 为闭集。对自然数
`n`，这里将 `Γ_S(I^•)` 的 `n` 次上同调层与
`V ↦ H^n(V, V \ S; ℚ)` 的层化等同起来。其中 `ℚ → I^•` 为内射解消，`Γ_S`
取在 `S` 以外为零的截面。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportInjectiveCohomologySheafIsoRelative
    (S : Closeds (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) (n : ℕ) :
    -- `RΓ_S(ℚ)` 的第 `n` 个上同调层。
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportInjectiveComplex X S).homology (n : ℤ) ≅
      𝓗_[S]^n(TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); ℚ) :=
  letI : ∀ V : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X), ParacompactSpace V := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openParacompactSpace X
  (asIso (HomologicalComplex.homologyMap
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportedSingularToAmbientInjective X S.compl) (n : ℤ))).symm ≪≫
      _root_.OAI.AlgebraicTopology.Support.SingularCohomologySheafComparison.Singular.supportedSingularCohomologySheafIsoRelative
        (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) S S.isClosed n

section

variable (x : X.left) {p : ℕ} (hx : Order.coheight x = p)

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`x` 为概形点，`Z` 为其
在 `X` 中的约化闭包。对自然数 `p`，这里给出 `H^{2p}_{Z(ℂ)}(X(ℂ); ℚ)`，
它由有理常值层的一个选定内射解消中以 `Z(ℂ)` 为支撑的子层
的整体截面计算得到。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.CycleComponentSupportedCohomology (p : ℕ) : AddCommGrpCat :=
  -- `H^{2p}_{Z(ℂ)}(X(ℂ); ℚ)`，其中 `Z` 是以 `x` 为泛点的子簇。
  (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation
    -- `X(ℂ)`.
    (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
    -- 整体截面，即整个 `X(ℂ)` 上的截面。
    ⊤).mapHomologicalComplex ℤᵘᵖ).obj
    -- `RΓ_{Z(ℂ)}(ℚ)`.
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportInjectiveComplex X
      -- 将 `Z(ℂ)` 视为 `X(ℂ)` 的闭子集。
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentAnalyticClosedSupport X x))).homology
    -- `2p` 次。
    (2 * (p : ℤ))

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`x` 为概形点，`Z` 为其
在 `X` 中的约化闭包。记 `S = Z(ℂ)`、`U = X(ℂ) \ Z_sing(ℂ)`，并将
`V ↦ H^{2p}(V, V \ S; ℚ)` 的层化记作 `𝓗^{2p}_S`。对自然数 `p`，这里给出阿贝尔群
`Γ(U, 𝓗^{2p}_S)`，它由局部相对上同调层在去掉 `Z` 的奇异点集后
所得开集上的截面组成。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.CycleComponentSmoothCoclassSections (p : ℕ) : AddCommGrpCat :=
  -- `𝓗^{2p}_{Z(ℂ)}` 在 `X(ℂ) \ Z_sing(ℂ)` 上的截面，其中支撑为 `Z(ℂ)`，次数为 `2p`。
  (𝓗_[_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentSupport X x]^(2 * p)(TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); ℚ)).presheaf.obj
      -- 开集 `X(ℂ) \ Z_sing(ℂ)`。
      (op (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothSupportAmbientOpen X x))

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为余维为 `p`、
泛点为 `x` 的整子簇。记 `S = Z(ℂ)`、`U = X(ℂ) \ Z_sing(ℂ)`，并将
`V ↦ H^{2p}(V, V \ S; ℚ)` 的层化记作 `𝓗^{2p}_S`。这里给出同构
`H^{2p}_S(X(ℂ); ℚ) ≅ Γ(U, 𝓗^{2p}_S)`。它先将带支撑的上同调类限制到 `U`，再取其局部
相对上同调类。光滑点集上的纯性与以奇异点集为支撑的上同调
的消失性保证该映射可逆。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSupportedClassNormalizationIso :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.CycleComponentSupportedCohomology X x p ≅ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.CycleComponentSmoothCoclassSections X x p :=
  have he : ((2 * p : ℕ) : ℤ) = 2 * (p : ℤ) := by omega
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSupportExtensionIso X x hx ≪≫
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothSupportLowestSectionCohomologyIso X x hx ≪≫
      (he ▸ (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothSupportAmbientOpen X x)).mapIso
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexSupportInjectiveCohomologySheafIsoRelative X
            (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentAnalyticClosedSupport X x) (2 * p)))

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为余维为 `p`、
泛点为 `x` 的整子簇。记 `S = Z(ℂ)`、`U = X(ℂ) \ Z_sing(ℂ)`，并将
`V ↦ H^{2p}(V, V \ S; ℚ)` 的层化记作 `𝓗^{2p}_S`。加法映射 `Γ(U,
𝓗^{2p}_S) → H^{2p}_S(X(ℂ); ℚ)` 将每个截面映到整个 `X(ℂ)` 上与之唯一对应的带支撑上同调类。
它是先作限制再取局部相对上同调类所得映射的逆。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentExtendSmoothCoclass :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.CycleComponentSmoothCoclassSections X x p →+ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.CycleComponentSupportedCohomology X x p :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSupportedClassNormalizationIso X x hx).inv.hom

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为余维为 `p`、泛点为
`x` 的整子簇。这里给出 `H^{2p}_{Z(ℂ)}(X(ℂ);ℚ)` 中的一个类，它是从
有理常值层的一个内射解消中以 `Z(ℂ)` 为支撑的截面计算得到的。
沿 `Z` 的光滑点集，其局部类在各法空间的复定向类
上的取值均为 `1`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSupportedInjectiveClass : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.CycleComponentSupportedCohomology X x p :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentExtendSmoothCoclass X x hx
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothSupportCoclassSection X x hx)

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为余维为 `p`、泛点为
`x` 的整子簇。这里给出 `H^{2p}_{Z(ℂ)}(X(ℂ);ℚ)` 中满足如下条件的类，即沿
`Z` 的光滑点集，其局部类在各法空间的复定向类上
取值为 `1`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSheafSupportedClass :
    -- `H^{2p}_{Z(ℂ)}(X(ℂ); ℚ)`.
    H_[_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentAnalyticClosedSupport X x]^(2 * p)(X; ℚ) :=
  have he : 2 * (p : ℤ) = ((2 * p : ℕ) : ℤ) := by omega
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.rationalSupportAddEquivSupportedInjectiveHomology X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentAnalyticClosedSupport X x)
    (2 * p)).symm (he ▸ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSupportedInjectiveClass X x hx)

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为余维为 `p`、泛点为
`x` 的整子簇。基本上同调类 `[Z] ∈ H^{2p}(X(ℂ);ℚ)` 是通过遗忘
`H^{2p}_{Z(ℂ)}(X(ℂ);ℚ)` 中相应类的支撑而得到的，该类沿光滑点集的局部类
在各法空间的复定向类上的取值均为 `1`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSheafClass : H^(2 * p)(X; ℚ) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.forgetSupport ℚ X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentAnalyticClosedSupport X x) (2 * p)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSheafSupportedClass X x hx)

end

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`p` 为自然数。这里给出
`H^{2p}(X(ℂ); ℚ)` 的有理子空间，它由 `X` 的所有余维为 `p` 的整闭子簇
的基本上同调类张成。各子簇的基本类均通过其光滑点集上
法空间的复定向归一化。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.algebraicCycleClassSpan (p : ℕ) : Submodule ℚ (H^(2 * p)(X; ℚ)) :=
  sSup {Submodule.span ℚ {_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSheafClass X x hx} |
    (x : X.left) (hx : Order.coheight x = p) }

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.FundamentalClass

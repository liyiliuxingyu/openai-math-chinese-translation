/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularFlasqueModel

namespace OAI.AlgebraicTopology.Support.SingularFlasqueOn

/-!
# 仅用于证明的构造

这些构造用于证明与下述模块中各项定义有关的结果
`HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularFlasqueModel`。
从猜想的陈述到这些构造的每条依赖路径都要经过证明，因此陈述本身
不会检视这些构造。由证明无关性可知，它们的具体实现无关紧要。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace _root_.HomologicalComplex

section
namespace Singular

variable (X : TopCat.{0})

variable (hX : ∀ (x : X) (V : Opens X), x ∈ V →
  ∃ (W : Opens X), x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)

variable [T2Space X] [∀ V : Opens X, ParacompactSpace V]

/-- 此比较映射在每个开集的截面上都是拟同构。
这一更强的结论对于应用局部法切片计算至关重要。 -/
theorem supportedSingularToInjectiveComplex_onOpen_quasiIso (U V : Opens X) :
    QuasiIso (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).map
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX U)) :=
  _root_.OAI.AlgebraicTopology.Support.FlasqueComparison.TopCat.Sheaf.supportedSections_map_quasiIso_of_flasque X U V
    (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.singularToConstantInjectiveComplex X hX) 0 0 (fun _ => inferInstance) (fun _ => inferInstance)

/-- 设 `X` 为 Hausdorff 空间，其每个开子集均仿紧，且具有由可缩开
邻域组成的基。设 `C` 为层化后的有理系数奇异上链复形，`I` 为有理常值层的一个内射
分解。给定开集 `U,V ⊆ X`，保持增广的比较映射
`C → I` 诱导同构 `H^n(Γ_{X \ U}(V,C)) ≅ H^n(Γ_{X \ U}(V,I))`。这里
`V` 上的带支撑截面是在 `V ∩ U` 上为零的截面，`n` 为任意整数。 -/
def supportedSingularInjectiveHomologyIso (U V : Opens X) (n : ℤ) :
    ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj
      (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X U))).homology n ≅
    ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).obj
        (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X)))).homology n :=
  let f := ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).map
    (_root_.OAI.AlgebraicTopology.Support.SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX U)
  letI : QuasiIso f := supportedSingularToInjectiveComplex_onOpen_quasiIso X hX U V
  asIso (HomologicalComplex.homologyMap f n)

end Singular
end

end

end OAI.AlgebraicTopology.Support.SingularFlasqueOn

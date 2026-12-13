/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.FlasqueComparison
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenInjectiveResolution
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution

namespace OAI.AlgebraicTopology.Support.SingularFlasqueModel

/-!
# 带支撑内射解消的奇异上链模型

在具有可缩开集基的空间上，奇异上链的增广给出有理常值层的
分解。我们按严格的归一化条件将这一增广延拓到固定的内射解消。
在遗传仿紧的 Hausdorff 空间上，奇异模型的每一项均为松层，
因此带支撑的比较映射在层的层面以及在每个开集上
都是拟同构。上述一般拓扑引理假设存在可缩开集基，
下文将为光滑情形下复点空间的应用构造这样的基。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace _root_.HomologicalComplex

section
namespace Singular

variable (X : TopCat.{0})

/-- 设 `X` 为拓扑空间。此层复形通过逐次层化有理系数
奇异上链预层得到。它的微分由奇异上边界
算子诱导，并以零延拓到负整数次。 -/
def rationalSingularCochainComplex : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℤ :=
  (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex ℚ X).extend ComplexShape.embeddingUpNat

/-- 设 `X` 为拓扑空间。这是有理常值层的一个选定内射解消
`ℚ_X → I^•` 中以整数为指标的复形，各负次项均为零。 -/
def rationalConstantInjectiveComplex : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℤ :=
  -- 内射解消 `ℚ_X → I^•`。
  (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).cocomplex.extend
    ComplexShape.embeddingUpNat

instance rationalSingularCochainComplex_isStrictlyGE :
    (rationalSingularCochainComplex X).IsStrictlyGE 0 := by
  dsimp [rationalSingularCochainComplex]
  infer_instance

instance rationalConstantInjectiveComplex_isStrictlyGE :
    (rationalConstantInjectiveComplex X).IsStrictlyGE 0 := by
  dsimp [rationalConstantInjectiveComplex]
  infer_instance

instance rationalConstantInjectiveComplex_injective (n : ℤ) :
    Injective ((rationalConstantInjectiveComplex X).X n) :=
  _root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.injective_extend_nat _
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).injective n

variable (hX : ∀ (x : X) (V : Opens X), x ∈ V →
  ∃ (W : Opens X), x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)

/-- 设 `X` 为具有可缩开集基的拓扑空间。以 `C^•` 表示
层化后的有理系数奇异上链复形，以 `ℚ_X → I^•` 表示一个选定的内射解消。
这里选取映射 `C^• → I^•`，使其与常值上链的包含映射 `ℚ_X[0] → C^•`
的复合等于分解的增广映射。复形均以自然数为指标。 -/
def singularToConstantInjectiveResolution :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex ℚ X ⟶
      (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).cocomplex :=
  letI : Mono (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.constantsToSingularCochainSheafComplex ℚ X) :=
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainResolution.constantsToSingularCochainSheafComplex_mono ℚ X
  letI : QuasiIso (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.constantsToSingularCochainSheafComplex ℚ X) :=
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainResolution.constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℚ hX
  _root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.liftToInjectiveNat (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.constantsToSingularCochainSheafComplex ℚ X)
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).ι
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).injective

/-- 该比较映射严格保持指定的有理常值层增广映射。 -/
@[reassoc (attr := simp)]
lemma constants_comp_singularToConstantInjectiveResolution :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.constantsToSingularCochainSheafComplex ℚ X ≫ singularToConstantInjectiveResolution X hX =
      (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).ι := by
  let : Mono (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.constantsToSingularCochainSheafComplex ℚ X) :=
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainResolution.constantsToSingularCochainSheafComplex_mono ℚ X
  let : QuasiIso (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.constantsToSingularCochainSheafComplex ℚ X) :=
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainResolution.constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℚ hX
  exact _root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveTo.CochainComplex.comp_liftToInjectiveNat _ _
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).injective

instance singularToConstantInjectiveResolution_quasiIso :
    QuasiIso (singularToConstantInjectiveResolution X hX) := by
  let a := _root_.OAI.AlgebraicTopology.Singular.SheafCochain.constantsToSingularCochainSheafComplex ℚ X
  let : QuasiIso a :=
    _root_.OAI.AlgebraicTopology.Singular.SheafCochainResolution.constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℚ hX
  have : QuasiIso (a ≫ singularToConstantInjectiveResolution X hX) := by
    rw [constants_comp_singularToConstantInjectiveResolution]
    exact (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)).quasiIso
  exact quasiIso_of_comp_left a _

/-- 设 `X` 为具有可缩开集基的拓扑空间。从层化后的有理系数奇异上链复形
到 `ℚ_X` 的一个选定内射解消的此映射延拓了常系数上的恒等映射。
两个复形均以整数为指标，且在负次数上均为零。 -/
def singularToConstantInjectiveComplex :
    rationalSingularCochainComplex X ⟶ rationalConstantInjectiveComplex X :=
  HomologicalComplex.extendMap (singularToConstantInjectiveResolution X hX)
    ComplexShape.embeddingUpNat

instance singularToConstantInjectiveComplex_quasiIso :
    QuasiIso (singularToConstantInjectiveComplex X hX) :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr inferInstance

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开集。在每个非负次数上，取层化后的
有理系数奇异上链限制到 `U` 的映射的核。该核由支撑于
闭集 `X \ U` 的层截面组成。奇异上边界算子给出微分，
各负次项均为零。 -/
def supportedRationalSingularCochainComplex (U : Opens X) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℤ :=
  -- 对有理系数奇异上链的层复形施以 `Γ_{X \ U}`。
  ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).obj
    -- 层复形 `C^•_sing(-; ℚ)`。
    (rationalSingularCochainComplex X)

/-- 设 `X` 具有可缩开集基，`U ⊆ X` 为开集。映射 `Γ_{X \ U}(C^•)
→ Γ_{X \ U}(I^•)` 由以下限制得到。将从层化后的有理系数奇异上链复形
`C^•` 到 `ℚ_X` 的内射解消 `I^•` 的保持增广的比较映射，限制到由
在 `U` 上为零的截面构成的子层上。 -/
def supportedSingularToInjectiveComplex (U : Opens X) :
    supportedRationalSingularCochainComplex X U ⟶
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).obj
        (rationalConstantInjectiveComplex X) :=
  ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).map
    (singularToConstantInjectiveComplex X hX)

variable [T2Space X] [∀ V : Opens X, ParacompactSpace V]

instance rationalSingularCochainComplex_isFlasque (n : ℤ) :
    ((rationalSingularCochainComplex X).X n).IsFlasque := by
  apply _root_.OAI.AlgebraicTopology.Sheaf.FlasqueExtendNat.TopCat.extendNat_term_isFlasque
  intro m
  change (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf ℚ X m).IsFlasque
  infer_instance

/-- 在层复形的层面上，可用带支撑的奇异上链
计算带支撑的内射模型。 -/
instance supportedSingularToInjectiveComplex_quasiIso (U : Opens X) :
    QuasiIso (supportedSingularToInjectiveComplex X hX U) :=
  _root_.OAI.AlgebraicTopology.Support.FlasqueComparison.TopCat.Sheaf.sheafSectionsSupportedOutside_map_quasiIso_of_flasque X U
    (singularToConstantInjectiveComplex X hX) 0 0 (fun _ => inferInstance) (fun _ => inferInstance)

end Singular
end

end

end OAI.AlgebraicTopology.Support.SingularFlasqueModel

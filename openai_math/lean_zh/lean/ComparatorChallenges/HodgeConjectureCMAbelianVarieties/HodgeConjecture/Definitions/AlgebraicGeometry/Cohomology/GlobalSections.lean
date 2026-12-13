/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.Constant
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularSheafComparison
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueQuasiIso
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.InjectiveFlasque
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Factorizations.CM5a
import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexSingle

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.Cohomology.GlobalSections

open _root_.AlgebraicGeometry
open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 奇异上同调与整体截面

本文件证明，在仿紧 Hausdorff 空间上，有理奇异上同调可与
层化的奇异上链解消的整体截面复形的上同调相等同。同时还计算了
该分解在遗传仿紧 Hausdorff 空间上的超上同调。

导出比较采用有下界且逐项内射的替换。利用
`Sheaf.FlasqueQuasiIso` 中的映射锥论证可知，该替换的拟同构在取整体截面后
仍为拟同构。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace


namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

section

variable {Y : TopCat.{0}}

/-- 设 `Y` 为拓扑空间，`F` 为 `Y` 上的阿贝尔群层。此加法群
同构 `Hom(ℤ_Y, F) ≃ Γ(Y, F)` 将层态射映为其在常值整体截面
`1` 上的取值。逆映射将截面 `s` 映为如下态射，它把每个局部常值的整数值函数映为
`s` 的相应倍数。 -/
def integerConstantHomAddEquivGlobalSections
    (F : TopCat.Sheaf AddCommGrpCat Y) :
    letI : AddCommGroup ((_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor Y).obj (AddCommGrpCat.of ℤ) ⟶ F) :=
      (inferInstance : Preadditive (TopCat.Sheaf AddCommGrpCat Y)).homGroup _ _
    ((_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor Y).obj (AddCommGrpCat.of ℤ) ⟶ F) ≃+ F.presheaf.obj (.op (⊤ : Opens Y)) := by
  letI : AddCommGroup ((_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor Y).obj (AddCommGrpCat.of ℤ) ⟶ F) :=
    (inferInstance : Preadditive (TopCat.Sheaf AddCommGrpCat Y)).homGroup _ _
  exact ((constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat
      isTerminalTop).homAddEquiv (AddCommGrpCat.of ℤ) F).trans <|
    AddCommGrpCat.homAddEquiv.trans (zmultiplesAddHom (F.presheaf.obj (.op ⊤))).symm

/-- 整数常值层所给出的态射群与整体截面群之间的等价关于层是自然的。 -/
lemma integerConstantHomAddEquivGlobalSections_naturality
    {F G : TopCat.Sheaf AddCommGrpCat Y} (f : F ⟶ G)
    (g : (_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor Y).obj (AddCommGrpCat.of ℤ) ⟶ F) :
    integerConstantHomAddEquivGlobalSections G (g ≫ f) =
      f.hom.app (.op (⊤ : Opens Y))
        (integerConstantHomAddEquivGlobalSections F g) := rfl

end

/-- 设 `Y` 为拓扑空间。这个定义在 `Y` 上、以整数为指标的阿贝尔群层复形
在零次取整数常值层 `ℤ_Y`，其余各次均取零层，
所有微分都为零。 -/
def integerConstantSingleComplex (Y : TopCat.{0}) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℤ :=
  (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat Y) 0).obj
    ((_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor Y).obj (AddCommGrpCat.of ℤ))

/-- 设 `Y` 为拓扑空间，`K` 为以整数为指标的阿贝尔群层复形，
定义在 `Y` 上。复形 `Γ(Y, K)` 以 `Γ(Y, K^n)` 为 `n` 次项，其微分为
`K` 的微分在整体截面上诱导的映射。 -/
def globalSectionsComplexInt (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℤ) :
    -- `Γ(Y, K^•)`.
    CochainComplex AddCommGrpCat ℤ :=
  _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsComplex K

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `Y` 为拓扑空间。这个自然同构将阿贝尔群层上的两个函子 `F ↦ Hom(ℤ_Y,
F)` 和 `F ↦ Γ(Y, F)` 相等同，具体做法是将每个态射在常值
截面 `1` 上求值。 -/
def integerConstantHomIsoGlobalSectionsFunctor (Y : TopCat.{0}) :
    preadditiveCoyoneda.obj (.op ((_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor Y).obj (AddCommGrpCat.of ℤ))) ≅
      _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y :=
  NatIso.ofComponents
    (fun F ↦ (integerConstantHomAddEquivGlobalSections F).toAddCommGrpIso)
    (fun {F G} f ↦ by
      apply AddCommGrpCat.hom_ext
      ext g
      change f.hom.app (.op (⊤ : Opens Y))
          (integerConstantHomAddEquivGlobalSections F g) =
        integerConstantHomAddEquivGlobalSections G (g ≫ f)
      exact (integerConstantHomAddEquivGlobalSections_naturality f g).symm)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `Y` 为拓扑空间，`K` 为以整数为指标的阿贝尔群层复形。
在 `1` 上求值得到复形同构 `Hom^•(ℤ_Y[0], K) ≅ Γ(Y, K)`。 -/
def homComplexSingleIntegerIsoGlobalSections
    (Y : TopCat.{0}) (K : CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℤ) :
    CochainComplex.HomComplex (integerConstantSingleComplex Y) K ≅
      globalSectionsComplexInt Y K :=
  let pre := (inferInstance : Preadditive (TopCat.Sheaf AddCommGrpCat Y))
  letI : Preadditive (TopCat.Sheaf AddCommGrpCat Y) := pre
  letI : (_root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  _root_.OAI.Algebra.Homology.HomComplexSingle.CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
      ((_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor Y).obj (AddCommGrpCat.of ℤ)) K ≪≫
    (NatIso.mapHomologicalComplex (integerConstantHomIsoGlobalSectionsFunctor Y)
      ℤᵘᵖ).app K

end Sheaf
end TopCat

section
namespace ComplexPoint

open _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

variable (X : Over (Spec ↧ℂ))

local instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.bettiGlobalSectionsHasDerivedCategory :
    HasDerivedCategory (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) :=
  HasDerivedCategory.standard (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)

/-- 设 `X` 为 `ℂ` 上的概形。这里将其解析空间上的两个复形相等同。其一是将
整数常值层置于以自然数为指标的复形的零次，再作零延拓，其二是
将同一个层直接置于以整数为指标的复形的零次。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexIntIsoSingle :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexInt X ≅
      _root_.OAI.AlgebraicGeometry.Cohomology.GlobalSections.TopCat.Sheaf.integerConstantSingleComplex
        (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) :=
  HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
    𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); ℤ) 0 0 rfl

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cohomology.GlobalSections

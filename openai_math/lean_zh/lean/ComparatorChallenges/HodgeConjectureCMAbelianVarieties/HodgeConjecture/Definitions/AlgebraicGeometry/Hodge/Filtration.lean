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

import HodgeConjecture.Lemmas.Algebra.FieldToComplex
import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.HolomorphicDeRham
import HodgeConjecture.Lemmas.LinearAlgebra.HodgeStructure
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
import HodgeConjecture.Mathlib.Algebra.Homology.StupidTruncation
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.CategoryTheory.Localization.SmallShiftedHom
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Int.Cast.Lemmas

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.Hodge.Filtration

open scoped OAI.AlgebraicGeometry.Hodge.HolomorphicDeRham.ComplexPoint

open _root_.AlgebraicGeometry

/-!
# Hodge 滤过

本文件在光滑复概形的复点所成的解析空间上定义常值层上同调和
全纯 de Rham 超上同调。常值层上同调采用 Mathlib 中的
层上同调。超上同调用 Mathlib 在拟同构的局部化中提供的
小平移态射表示。对于常值层复形，它与层上同调
一致。这样就无须在公开的类型中指明对导出范畴的某个非典范选取。

对全纯 de Rham 复形作朴素截断，只保留形式次数至少为 `p` 的项，所得复形映入
完整复形。此映射在超上同调上的像就是 Hodge 滤过 `F^p`。有理 Hodge
类即其 de Rham 像属于 `F^p` 的有理上同调类。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace
open scoped TensorProduct

section
namespace ComplexPoint

open _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

variable (K : Type) [Field K] [Algebra K ℂ]
variable (X : Over (Spec ↧ℂ))

/- 空间上的层就是其开集所成的景上的层。Mathlib 的层上同调
按后一种写法查找范畴实例。 -/
attribute [local implicit_reducible] TopCat.Sheaf TopCat.instCategorySheaf

def siteSheafHom {Y : TopCat} {F G : TopCat.Sheaf AddCommGrpCat Y} (f : F ⟶ G) :
    (show CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat from F) ⟶
      (show CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat from G) :=
  f

lemma siteSheafHom_comp {Y : TopCat} {F G H : TopCat.Sheaf AddCommGrpCat Y}
    (f : F ⟶ G) (g : G ⟶ H) :
    siteSheafHom (f ≫ g) = siteSheafHom f ≫ siteSheafHom g := by
  rfl

lemma siteSheafHom_id {Y : TopCat} {F : TopCat.Sheaf AddCommGrpCat Y} :
    siteSheafHom (𝟙 F) =
      𝟙 (show CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat from F) := by
  rfl

/-- 设 `X` 为 `ℂ` 上的概形，并赋予 `X(ℂ)` 解析拓扑。这里给出
`X(ℂ)` 上的阿贝尔群层范畴。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf :=
  TopCat.Sheaf AddCommGrpCat (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))

local instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticHasDerivedCategory :
    HasDerivedCategory (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) :=
  HasDerivedCategory.standard (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)

/-- 设 `K` 为域，且已指定它到 `ℂ` 的嵌入，`X` 为 `ℂ` 上的概形。
解析空间 `X(ℂ)` 上的这个常值层态射将局部常值的 `K` 值函数
映为视作取值于 `ℂ` 的同一函数。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheaf :
    𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K) ⟶ 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); ℂ) :=
  (_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor ↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)).map
    (AddCommGrpCat.ofHom (algebraMap K ℂ).toAddMonoidHom)

/-- 设 `K` 为域，`X` 为 `ℂ` 上的概形。解析空间
`X(ℂ)` 上这个以整数为指标的复形在零次为常值层 `K`，在其他各次均为零层，
且各微分均为零。 -/
@[implicit_reducible]
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt :
    CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ :=
  ((CochainComplex.single₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)).obj
    𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K)).extend ComplexShape.embeddingUpNat

instance : (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt K X).IsStrictlyGE 0 := by
  unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt
  infer_instance

/-- 设 `K` 为域，且已指定它到 `ℂ` 的嵌入，`X` 为 `ℂ` 上的概形。
这个以整数为指标的复形之间的映射在零次的常值层上作用为 `K → ℂ`。
两个复形在其他各次均为零。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheafComplexInt :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt K X ⟶
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantComplexSheafComplexInt X :=
  HomologicalComplex.extendMap
    ((CochainComplex.single₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)).map
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheaf K X)) ComplexShape.embeddingUpNat

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。对嵌入
`ℂ` 的域 `K`，这个映射 `K[0] → Ω^•` 通过该嵌入将局部常值的 `K` 值函数映为
全纯零次形式。这里 `Ω^•` 是由全纯微分形式的层
构成的复形，其微分为外微分。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToHolomorphicDeRhamComplexInt [IsIntegral X.left] [Smooth X.hom] :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt K X ⟶ Ω•(X) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheafComplexInt K X ≫
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt X

/-- 设 `X` 为 `ℂ` 上的概形，并赋予 `X(ℂ)` 解析拓扑。这个以整数为指标的
复形在零次为整数常值层，在其他各次均为零层，
且各微分均为零。 -/
@[implicit_reducible]
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexInt :
    CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ :=
  ((CochainComplex.single₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)).obj
    𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); ℤ)).extend ComplexShape.embeddingUpNat

/-- 设 `K` 为域，`X` 为 `ℂ` 上的概形，且 `q ∈ K`。解析空间 `X(ℂ)` 上常值层
`K` 的这个自态射将每个局部常值函数乘以 `q`。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf (q : K) :
    𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K) ⟶ 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K) :=
  (_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor ↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)).map
    (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft q))

omit [Algebra K ℂ] in
@[simp] lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_one : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X 1 = 𝟙 _ := by
  have h : AddCommGrpCat.ofHom (AddMonoidHom.id K) = 𝟙 (AddCommGrpCat.of K) := by
    apply AddCommGrpCat.hom_ext
    rfl
  change (_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor ↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)).map
      (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft 1)) =
    𝟙 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K)
  rw [_root_.OAI.Algebra.Ring.Basic.AddMonoidHom.mulLeft_one, h]
  exact (_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor ↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)).map_id (AddCommGrpCat.of K)

omit [Algebra K ℂ] in
@[simp] lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_add (a b : K) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X (a + b) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X a + _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X b := by
  have h : AddCommGrpCat.ofHom (AddMonoidHom.mulLeft a + AddMonoidHom.mulLeft b) =
      AddCommGrpCat.ofHom (AddMonoidHom.mulLeft a) +
        AddCommGrpCat.ofHom (AddMonoidHom.mulLeft b) :=
    AddCommGrpCat.hom_ext rfl
  change (_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor ↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)).map
      (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (a + b))) = _
  rw [_root_.OAI.Algebra.Ring.Basic.AddMonoidHom.mulLeft_add, h, Functor.map_add]
  rfl

omit [Algebra K ℂ] in
@[simp] lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_mul (a b : K) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X (a * b) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X b ≫ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X a := by
  have h : AddCommGrpCat.ofHom
      ((AddMonoidHom.mulLeft a).comp (AddMonoidHom.mulLeft b)) =
      AddCommGrpCat.ofHom (AddMonoidHom.mulLeft b) ≫
        AddCommGrpCat.ofHom (AddMonoidHom.mulLeft a) :=
    AddCommGrpCat.hom_ext rfl
  change (_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor ↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)).map
      (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (a * b))) = _
  rw [_root_.OAI.Algebra.Ring.Basic.AddMonoidHom.mulLeft_mul, h, Functor.map_comp]
  rfl

/-- 先在 `K` 中乘以 `q` 再嵌入 `ℂ`，与先嵌入再
乘以 `algebraMap K ℂ q` 的结果相同。 -/
lemma ofHom_algebraMap_comp_complexScalarSMul (q : K) :
    AddCommGrpCat.ofHom ↑(algebraMap K ℂ) ≫
        AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom ℂ (algebraMap K ℂ q)) =
      AddCommGrpCat.ofHom (AddMonoidHom.mulLeft q) ≫
        AddCommGrpCat.ofHom ↑(algebraMap K ℂ) := by
  ext r
  simp [map_mul]

/-- 将包含映射 `K → ℂ` 诱导的常值预层映射与复数常值预层上的
标量乘法（乘以 `algebraMap K ℂ q`）依次复合，得到的正是
复合加法映射所诱导的常值预层映射。 -/
lemma const_map_algebraMap_comp_complexScalarPresheaf (q : K) : (Functor.const (Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))ᵒᵖ).map (AddCommGrpCat.ofHom ↑(algebraMap K ℂ)) ≫
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarPresheaf X ((algebraMap K ℂ) q) =
  (Functor.const (Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))ᵒᵖ).map
    (AddCommGrpCat.ofHom (algebraMap K ℂ : K →+ ℂ) ≫ AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom ℂ ((algebraMap K ℂ) q))) := rfl

/-- 将 `K` 值常数嵌入复常数的映射与标量乘法
可交换。 -/
lemma fieldToComplexConstantSheaf_scalar (q : K) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheaf K X ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarSheaf X (algebraMap K ℂ q) =
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X q ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheaf K X := by
  change siteSheafHom
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheaf K X ≫
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarSheaf X (algebraMap K ℂ q)) =
    siteSheafHom
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X q ≫
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheaf K X)
  rw [siteSheafHom_comp, siteSheafHom_comp]
  simp only [siteSheafHom,
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheaf,
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf,
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarSheaf,
    constantSheaf, _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.const,
    _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor]
  let sheafify := presheafToSheaf
    (Opens.grothendieckTopology (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
    AddCommGrpCat
  let constantPresheaf :
      AddCommGrpCat ⥤
        (Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))ᵒᵖ ⥤
          AddCommGrpCat :=
    Functor.const (Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))ᵒᵖ
  change sheafify.map
      (constantPresheaf.map (AddCommGrpCat.ofHom ↑(algebraMap K ℂ))) ≫
      sheafify.map
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarPresheaf X
          (algebraMap K ℂ q)) =
    sheafify.map (constantPresheaf.map (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft q))) ≫
      sheafify.map
        (constantPresheaf.map (AddCommGrpCat.ofHom ↑(algebraMap K ℂ)))
  rw [← sheafify.map_comp,
    const_map_algebraMap_comp_complexScalarPresheaf,
    ← sheafify.map_comp, ← constantPresheaf.map_comp,
    ofHom_algebraMap_comp_complexScalarSMul]

/-- 设 `K` 为域，`X` 为 `ℂ` 上的概形，且 `q ∈ K`。在解析空间 `X(ℂ)` 上，以整数为指标的
复形 `K[0]` 的这个自态射在零次常值层上的作用为乘以 `q`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex (q : K) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt K X ⟶
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt K X :=
  HomologicalComplex.extendMap
    ((CochainComplex.single₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)).map
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X q)) ComplexShape.embeddingUpNat

omit [Algebra K ℂ] in
@[simp] lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex_one : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X 1 = 𝟙 _ := by
  unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_one, (CochainComplex.single₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)).map_id,
    HomologicalComplex.extendMap_id]

omit [Algebra K ℂ] in
@[simp] lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex_add (a b : K) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X (a + b) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X a + _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X b := by
  unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_add, Functor.map_add, HomologicalComplex.extendMap_add]

omit [Algebra K ℂ] in
@[simp] lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex_mul (a b : K) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X (a * b) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X b ≫ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X a := by
  unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_mul, Functor.map_comp, HomologicalComplex.extendMap_comp]

/-- 在以整数为指标的复形上，将 `K` 值常数嵌入复常数的映射与
标量乘法可交换。 -/
lemma fieldToComplexConstantSheafComplexInt_scalar (q : K) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheafComplexInt K X ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarComplexInt X (algebraMap K ℂ q) =
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X q ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheafComplexInt K X := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToComplexConstantSheafComplexInt, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarComplexInt, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex,
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp, ← Functor.map_comp,
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarComplex, ← Functor.map_comp, fieldToComplexConstantSheaf_scalar]

/-- 从 `K` 系数复形到 de Rham 复形的比较映射与 `K` 上的标量乘法
可交换。 -/
lemma fieldToHolomorphicDeRhamComplexInt_scalar
    [IsIntegral X.left] [Smooth X.hom] (q : K) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToHolomorphicDeRhamComplexInt K X ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt X (algebraMap K ℂ q) =
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X q ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToHolomorphicDeRhamComplexInt K X := by
  unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToHolomorphicDeRhamComplexInt
  rw [Category.assoc, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt_scalar, ← Category.assoc,
    fieldToComplexConstantSheafComplexInt_scalar, Category.assoc]

/-- 设 `X` 为 `ℂ` 上的概形，并赋予 `X(ℂ)` 解析拓扑。这里给出以整数为指标的
阿贝尔群层复形之间的一类映射，它们在每个上同调层上
都诱导出同构。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms :=
  HomologicalComplex.quasiIso (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤᵘᵖ

noncomputable instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticHasSmallLocalizedShiftedHom
    (K L : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ) :
    Localization.HasSmallLocalizedShiftedHom.{1}
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) ℤ K L := by
  intro a b
  exact Localization.hasSmallLocalizedHom_of_isLocalization
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q

/-- 设 `X` 为 `ℂ` 上的概形，并赋予 `X(ℂ)` 解析拓扑。对于以整数为指标的
阿贝尔群层复形 `F`，其 `n` 次超上同调为 `ℍ^n(X(ℂ); F) =
Hom_D(ℤ[0], F[n])`。这里 `D` 为导出范畴，由形式地逆转在所有上同调层上
都诱导同构的映射得到，`ℤ` 为整数常值层。 -/
@[implicit_reducible]
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.Hypercohomology
    (K : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ) (n : ℤ) : Type 1 :=
  Localization.SmallShiftedHom.{1} (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexInt X) K n

/-- `ℍ^n(X; 𝒦)` 是解析空间 `X(ℂ)` 上的层复形 `𝒦` 在整数次数 `n` 的
超上同调。符号 `ℍ` 沿用
[P. Deligne，*Hodge 猜想*](https://www.claymath.org/wp-content/uploads/2022/02/MPPc.pdf) 第 51 页的记法。 -/
scoped notation:max "ℍ^" n:max "(" X "; " 𝒦 ")" => _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.Hypercohomology X 𝒦 n

/-- 解析层的 `Ext` 群在 `Type 1` 中计算。该实例在景的底范畴上
给出，这与 Mathlib 的层上同调查找该实例的方式一致。 -/
instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticHasExt :
    HasExt.{1} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))) AddCommGrpCat.{0}) :=
  fun _ _ _ _ ↦ Localization.hasSmallLocalizedHom_of_isLocalization
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q

/-- `H^n(X; K)` 是解析空间 `X(ℂ)` 上以常值层
`K` 为系数的 `n` 次层上同调，采用 Mathlib 中的定义。

文献中的 `H^n(X; K)` 只以簇 `X.left` 为参数，
这里则通过结构态射 `X` 给出该簇。 -/
scoped notation3:max "H^" n:max "(" X "; " K ")" =>
  Sheaf.H ((_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor ↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)).obj (AddCommGrpCat.of K)) n

/-- 设 `X` 为 `ℂ` 上的概形，并赋予 `X(ℂ)` 解析拓扑。以复数常值层为系数的 `n` 次
上同调为 `H^n(X(ℂ); ℂ) = ℍ^n(X(ℂ); ℂ[0])`。它是阿贝尔群层的导出范畴中
所有态射 `ℤ[0] → ℂ[n]` 构成的群。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.ComplexConstantCohomology (n : ℤ) : Type 1 :=
  ℍ^n(X; _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantComplexSheafComplexInt X)

noncomputable instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddCommGroup
    (K : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ) (n : ℤ) :
    AddCommGroup ℍ^n(X; K) :=
  fast_instance% (Localization.SmallShiftedHom.equiv
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q).addCommGroup

lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyEquiv_zero
    (K : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ) (n : ℤ) :
    (Localization.SmallShiftedHom.equiv
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q)
        (0 : ℍ^n(X; K)) = 0 := by
  rw [Equiv.zero_def, Equiv.apply_symm_apply]

lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyEquiv_add
    (K : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ) (n : ℤ)
    (α β : ℍ^n(X; K)) :
    (Localization.SmallShiftedHom.equiv
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q) (α + β) =
      (Localization.SmallShiftedHom.equiv
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q) α +
      (Localization.SmallShiftedHom.equiv
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q) β := by
  simp [Equiv.add_def]

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。全纯
de Rham 上同调 `H_dR^n(X)` 是层复形 `𝒪 → Ω¹ →
Ω² → ⋯` 的 `n` 次超上同调，复形的微分为外微分。该复形在所有负
次数上均为零。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.DeRhamHypercohomology [IsIntegral X.left] [Smooth X.hom] (n : ℤ) : Type 1 :=
  ℍ^n(X; Ω•(X))

@[inherit_doc _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.DeRhamHypercohomology]
scoped notation:max "H_dR^" n:max "(" X ")" => _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.DeRhamHypercohomology X n

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。
将局部常值复函数嵌入全纯零次形式，便得到此
等价 `H^n(X(ℂ); ℂ) ≃ ℍ^n(X(ℂ); Ω^•)`。由全纯 Poincaré 引理，包含映射
`ℂ[0] → Ω^•` 是拟同构。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamEquiv
    [IsIntegral X.left] [Smooth X.hom] (n : ℤ) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.ComplexConstantCohomology X n ≃ H_dR^n(X) :=
  Localization.SmallShiftedHom.postcompEquiv
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt X)
    (by
      change QuasiIso (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt X)
      infer_instance)
/-- 设 `X` 为 `ℂ` 上的概形，并赋予 `X(ℂ)` 解析拓扑。层复形映射 `f
: K → L` 诱导出这个加法映射 `ℍ^n(X(ℂ); K) → ℍ^n(X(ℂ); L)`。在导出范畴中，它
将 `α : ℤ[0] → K[n]` 映为其与 `f[n]` 的后复合。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap
    {K L : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ} (f : K ⟶ L) (n : ℤ) :
    ℍ^n(X; K) →+ ℍ^n(X; L) where
  toFun α := α.comp
      (Localization.SmallShiftedHom.mk₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) 0 rfl f)
      (zero_add n)
  map_zero' := by
    apply (Localization.SmallShiftedHom.equiv
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q).injective
    simp only [Localization.SmallShiftedHom.equiv_comp,
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyEquiv_zero, ShiftedHom.zero_comp]

  map_add' α β := by
    apply (Localization.SmallShiftedHom.equiv
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q).injective
    simp only [Localization.SmallShiftedHom.equiv_comp,
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyEquiv_add, ShiftedHom.add_comp]

lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smallShiftedHomMkZero_comp
    {K L M : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ}
    (f : K ⟶ L) (g : L ⟶ M) :
    Localization.SmallShiftedHom.mk₀
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl (f ≫ g) =
      (Localization.SmallShiftedHom.mk₀
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl f).comp
        (Localization.SmallShiftedHom.mk₀
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl g)
          (zero_add (0 : ℤ)) := by
  let e : Localization.SmallShiftedHom
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) K M (0 : ℤ) ≃
      ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) (0 : ℤ) :=
    Localization.SmallShiftedHom.equiv
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q
  apply e.injective
  rw [Localization.SmallShiftedHom.equiv_comp]
  simp [e, Functor.map_comp]

/-- 超上同调上的后复合运算保持复形映射的复合。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply
    {K L M : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ}
    (f : K ⟶ L) (g : L ⟶ M) (n : ℤ)
    (α : ℍ^n(X; K)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (f ≫ g) n α =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X g n
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X f n α) := by
  unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap
  dsimp
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smallShiftedHomMkZero_comp X]
  let β : Localization.SmallShiftedHom
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) K L (0 : ℤ) :=
    Localization.SmallShiftedHom.mk₀
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl f
  let γ : Localization.SmallShiftedHom
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) L M (0 : ℤ) :=
    Localization.SmallShiftedHom.mk₀
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl g
  simpa only using
    (Localization.SmallShiftedHom.comp_assoc
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) α β γ
      (zero_add n) (zero_add (0 : ℤ)) (zero_add n)).symm

/-- 超上同调上的后复合运算对复形映射具有加性。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_add_apply
    {C D : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ} (f g : C ⟶ D) (n : ℤ)
    (α : ℍ^n(X; C)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (f + g) n α =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X f n α + _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X g n α := by
  apply (Localization.SmallShiftedHom.equiv
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q).injective
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyEquiv_add]
  simp [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap, Localization.SmallShiftedHom.equiv_comp,
    Functor.map_add]

/-- 常值层复形就是将常值层置于零次所得的复形。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexIntIsoSingle :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt K X ≅
      (CochainComplex.singleFunctor (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) 0).obj 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K) :=
  HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K) 0 0 rfl

/-- 整数常值层复形即将 Mathlib 中层上同调的源对象
置于零次所得的复形。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexIntIsoSingleULift :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexInt X ≅
      (CochainComplex.singleFunctor (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) 0).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)))
          AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))) :=
  HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); ℤ) 0 0 rfl ≪≫
    (CochainComplex.singleFunctor (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) 0).mapIso
      ((_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor ↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)).mapIso
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso).symm

local instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticSiteHasDerivedCategory :
    HasDerivedCategory (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))) AddCommGrpCat.{0}) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticHasDerivedCategory X

/-- 源端比较态射，表示为从 Mathlib 中层上同调的源对象到
整数常值层复形的小平移态射。 -/
def constantIntegerComparison :=
  Localization.SmallShiftedHom.mk₀Inv (W := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexIntIsoSingleULift X).hom
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)

/-- 目标端比较态射，表示为从常值层复形到
置于零次的常值层的小平移态射。 -/
def constantFieldComparison :=
  Localization.SmallShiftedHom.mk₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexIntIsoSingle K X).hom

/-- 前复合源端比较态射与后复合复形映射
这两个运算可交换。 -/
lemma constantIntegerComparison_comp_comp_mk₀
    {L M : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ} (n : ℤ)
    (β : Localization.SmallShiftedHom (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X)
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexInt X) L n) (h : L ⟶ M) :
    ((constantIntegerComparison X).comp β (add_zero n)).comp
      (Localization.SmallShiftedHom.mk₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl h) (zero_add n) =
    (constantIntegerComparison X).comp
      (β.comp (Localization.SmallShiftedHom.mk₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl h)
        (zero_add n)) (add_zero n) :=
  Localization.SmallShiftedHom.comp_assoc (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) _ β _
    (add_zero n) (zero_add n) (by simp)

/-- 常值层复形的超上同调就是 Mathlib 中相应常值层的
层上同调。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology (n : ℕ) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.Hypercohomology X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt K X) n ≃+ H^n(X; K) where
  toEquiv :=
    (Localization.SmallShiftedHom.precompEquiv.{1} (W := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X)
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexIntIsoSingleULift X).hom
      ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance) (a := (n : ℤ))).symm.trans
    (Localization.SmallShiftedHom.postcompEquiv.{1} (W := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X)
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexIntIsoSingle K X).hom
      ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance) (a := (n : ℤ)))
  map_add' α β := by
    apply Abelian.Ext.ext
    rw [Abelian.Ext.add_hom]
    show Localization.SmallShiftedHom.equiv (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q
        (((constantIntegerComparison X).comp (α + β) _).comp (constantFieldComparison K X) _) =
      Localization.SmallShiftedHom.equiv (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q
        (((constantIntegerComparison X).comp α _).comp (constantFieldComparison K X) _) +
      Localization.SmallShiftedHom.equiv (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q
        (((constantIntegerComparison X).comp β _).comp (constantFieldComparison K X) _)
    simp only [Localization.SmallShiftedHom.equiv_comp, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyEquiv_add,
      ShiftedHom.add_comp, ShiftedHom.comp_add]
    rfl

omit [Algebra K ℂ] in
/-- 与 Mathlib 中层上同调的比较同构关于常值层映射具有自然性。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology_map {L : Type} [Field L]
    (f : 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K) ⟶ 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); L)) (n : ℕ)
    (α : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.Hypercohomology X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantFieldSheafComplexInt K X) n) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology L X n
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (HomologicalComplex.extendMap
        ((CochainComplex.single₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)).map f)
          ComplexShape.embeddingUpNat) n α) =
    Sheaf.H.map f n (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology K X n α) := by
  show ((constantIntegerComparison X).comp (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (HomologicalComplex.extendMap
        ((CochainComplex.single₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)).map f)
          ComplexShape.embeddingUpNat) n α) (add_zero _)).comp
      (constantFieldComparison L X) (zero_add _) =
    (((constantIntegerComparison X).comp α (add_zero _)).comp (constantFieldComparison K X)
      (zero_add _)).comp
      (Localization.SmallShiftedHom.mk₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) (0 : ℤ) rfl
        ((CochainComplex.singleFunctor (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) 0).map f)) (zero_add _)
  refine (constantIntegerComparison_comp_comp_mk₀ X _ _ _).trans (Eq.trans ?_
    ((congrArg (fun γ => γ.comp (Localization.SmallShiftedHom.mk₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X)
      (0 : ℤ) rfl ((CochainComplex.singleFunctor (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) 0).map f))
      (zero_add _)) (constantIntegerComparison_comp_comp_mk₀ X _ α _)).trans
        (constantIntegerComparison_comp_comp_mk₀ X _ _ _)).symm)
  congr 1
  change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X _ n (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X _ n α) =
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X _ n (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X _ n α)
  rw [← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply, ← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply]
  exact congrArg (fun g => _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X g n α)
    (_root_.OAI.Algebra.Homology.MapExtend.HomologicalComplex.extendSingleIso_hom_naturality ComplexShape.embeddingUpNat f 0 0 rfl)

omit [Algebra K ℂ] in
/-- 逆比较同构关于常值层映射具有自然性。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology_symm_map {L : Type} [Field L]
    (f : 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K) ⟶ 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); L)) (n : ℕ) (β : H^n(X; K)) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology L X n).symm (Sheaf.H.map f n β) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (HomologicalComplex.extendMap
        ((CochainComplex.single₀ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X)).map f)
          ComplexShape.embeddingUpNat) n
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology K X n).symm β) := by
  apply (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology L X n).injective
  rw [AddEquiv.apply_symm_apply, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology_map,
    AddEquiv.apply_symm_apply]

/-- 设 `X` 为 `ℂ` 上的概形，并赋予 `X(ℂ)` 解析拓扑。设半环 `R` 通过
自态射 `s(r)` 作用于层复形 `C`，且满足 `s(a+b) = s(a)+s(b)`、`s(1) = id` 和
`s(ab) = s(a) ∘ s(b)`。若 `ℍ^n(X(ℂ); C)` 上指定的标量作用由这些映射
诱导，则本构造赋予它相应的 `R`-模结构。 -/
noncomputable abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyModule {R : Type*} [Semiring R]
    {C : CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ} (s : R → (C ⟶ C)) (n : ℤ)
    [SMul R ℍ^n(X; C)]
    (smul_eq : ∀ (r : R) (α : ℍ^n(X; C)),
      r • α = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (s r) n α)
    (s_add : ∀ a b : R, s (a + b) = s a + s b)
    (s_one : s 1 = 𝟙 C)
    (s_mul : ∀ a b : R, s (a * b) = s b ≫ s a) :
    Module R ℍ^n(X; C) :=
  Module.ofMinimalAxioms
    (fun r α β => by
      rw [smul_eq, smul_eq, smul_eq]
      exact (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (s r) n).map_add α β)
    (fun a b α => by
      rw [smul_eq, smul_eq, smul_eq, s_add]
      exact _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_add_apply X (s a) (s b) n α)
    (fun a b α => by
      rw [smul_eq, smul_eq, smul_eq, s_mul]
      exact _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply X (s b) (s a) n α)
    (fun α => by
      rw [smul_eq, s_one]
      let e : ℍ^n(X; C) ≃
          ShiftedHom
            (DerivedCategory.Q.obj (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantIntegerSheafComplexInt X))
            (DerivedCategory.Q.obj C) n :=
        Localization.SmallShiftedHom.equiv
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticQuasiIsomorphisms X) DerivedCategory.Q
      apply e.injective
      simp [e, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap])

/-- 常值层上同调上的 `K` 作用，由系数层上的
标量乘法诱导。 -/
noncomputable instance (n : ℕ) :
    SMul K (H^n(X; K)) :=
  ⟨fun q α ↦ Sheaf.H.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X q) n α⟩

omit [Algebra K ℂ] in
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq (n : ℕ) (q : K) (α : H^n(X; K)) :
    q • α = Sheaf.H.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X q) n α := rfl

omit [Algebra K ℂ] in
lemma fieldScalarSheafCohomologyMap_comp_apply (a b : K) (n : ℕ) (α : H^n(X; K)) :
    Sheaf.H.map
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X b ≫
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X a) n α =
      Sheaf.H.map
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X a) n
        (Sheaf.H.map
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X b) n α) := by
  change Sheaf.H.map
      (siteSheafHom
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X b ≫
          _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X a)) n α =
    Sheaf.H.map
      (siteSheafHom
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X a)) n
      (Sheaf.H.map
        (siteSheafHom
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf K X b)) n α)
  rw [siteSheafHom_comp, Sheaf.H.map_comp_apply]

omit [Algebra K ℂ] in
lemma fieldScalarSheafCohomologyMap_id_apply (n : ℕ) (α : H^n(X; K)) :
    Sheaf.H.map (𝟙 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K)) n α = α := by
  change Sheaf.H.map
    (siteSheafHom (𝟙 𝓒(↧(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); K))) n α = α
  rw [siteSheafHom_id, Sheaf.H.map_id_apply]

/-- 给定 `ℂ` 上的概形 `X` 和域 `K`，常值层上同调 `H^n(X(ℂ); K)` 是一个 `K`-向量空间，标量作用于系数函数。 -/
noncomputable instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldCohomologyModule (n : ℕ) :
    Module K (H^n(X; K)) :=
  Module.ofMinimalAxioms
    (fun r α β => by
      rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq]
      exact map_add _ α β)
    (fun a b α => by
      rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_add]
      exact Sheaf.H.map_add_apply _ _ α)
    (fun a b α => by
      rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_mul]
      exact fieldScalarSheafCohomologyMap_comp_apply K X a b n α)
    (fun α => by
      rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarSheaf_one]
      exact fieldScalarSheafCohomologyMap_id_apply K X n α)

omit [Algebra K ℂ] in
/-- 与超上同调的比较同构将标量乘法对应到
复形上标量乘法所诱导的作用。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology_symm_smul (n : ℕ) (q : K) (α : H^n(X; K)) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology K X n).symm (q • α) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldScalarComplex K X q) n
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology K X n).symm α) := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.field_smul_eq, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology_symm_map]
  rfl

/-- 全纯 de Rham 超上同调上的复数作用，由全纯 de Rham 复形上的
标量乘法诱导。 -/
noncomputable instance
    [IsIntegral X.left] [Smooth X.hom] (n : ℤ) :
    SMul ℂ H_dR^n(X) :=
  ⟨fun c α ↦ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt X c) n α⟩

lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRham_complex_smul_eq [IsIntegral X.left] [Smooth X.hom]
    (n : ℤ) (c : ℂ) (α : H_dR^n(X)) :
    c • α = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt X c) n α :=
  rfl

/-- 全纯 de Rham 超上同调具有典范的复向量空间结构。 -/
noncomputable instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamHypercohomologyComplexModule
    [IsIntegral X.left] [Smooth X.hom] (n : ℤ) :
    Module ℂ H_dR^n(X) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyModule X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt X) n
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRham_complex_smul_eq X n) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt_add X)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt_one X)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt_mul X)

/-- 通过限制复标量，将 de Rham 超上同调视作 `K` 上的向量空间。 -/
noncomputable instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamHypercohomologyModule
    [IsIntegral X.left] [Smooth X.hom] (n : ℤ) :
    Module K H_dR^n(X) :=
  Module.restrictScalars K ℂ H_dR^n(X)

lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRham_field_smul_eq [IsIntegral X.left] [Smooth X.hom]
    (n : ℤ) (q : K) (α : H_dR^n(X)) :
    q • α = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt X (algebraMap K ℂ q)) n α :=
  rfl

/-- 限制复标量给出 de Rham 超上同调上的标量塔结构。 -/
noncomputable instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamHypercohomologyIsScalarTower
    [IsIntegral X.left] [Smooth X.hom] (n : ℤ) :
    IsScalarTower K ℂ H_dR^n(X) :=
  IsScalarTower.restrictScalars K ℂ H_dR^n(X)

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。给定域
`K` 到 `ℂ` 的嵌入，这个加法映射 `H^n(X(ℂ); K) → H_dR^n(X)` 由将
局部常值的 `K` 值函数嵌入全纯零次形式的映射诱导。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomology [IsIntegral X.left] [Smooth X.hom] (n : ℕ) :
    H^n(X; K) →+ H_dR^n(X) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToHolomorphicDeRhamComplexInt K X) n).comp
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology K X n).symm.toAddMonoidHom

/-- 从 `K` 系数上同调到 de Rham 上同调的比较映射与 `K` 上的标量乘法相容。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomology_smul
    [IsIntegral X.left] [Smooth X.hom] (n : ℕ)
    (q : K) (α : H^n(X; K)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomology K X n (q • α) =
      q • _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomology K X n α := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRham_field_smul_eq]
  unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomology
  simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyAddEquivConstantCohomology_symm_smul, ← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply,
    ← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply, fieldToHolomorphicDeRhamComplexInt_scalar]

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。给定域
`K` 到 `ℂ` 的嵌入，包含映射 `K[0] → Ω^•` 诱导出这个 `K`-线性映射，它从常值层
上同调 `H^n(X(ℂ); K)` 映到全纯 de Rham 上同调 `H_dR^n(X)`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomologyLinear
    [IsIntegral X.left] [Smooth X.hom] (n : ℕ) :
    H^n(X; K) →ₗ[K] H_dR^n(X) where
  toFun := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomology K X n
  map_add' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomology K X n).map_add
  map_smul' := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomology_smul K X n

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。给定
整数 `p`，复形 `F^p Ω^•` 在次数 `q ≥ p` 上为全纯 `q`-形式层，
在次数 `q < p` 上为零。保留下来的微分均为外微分。这就是
按形式次数所作的截断。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamComplex [IsIntegral X.left] [Smooth X.hom] (p : ℤ) :
    CochainComplex (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.AnalyticAdditiveSheaf X) ℤ :=
  Ω•(X).stupidTrunc (ComplexShape.embeddingUpIntGE p)

@[inherit_doc _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamComplex]
scoped notation:max "F^" p:max " Ω•" "(" X ")" => _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamComplex X p

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。给定
整数 `p`，映射 `F^p Ω^• → Ω^•` 在次数至少为
`p` 的全纯形式上是恒等映射，在低于 `p` 的次数上因源为零而是零映射。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamInclusion [IsIntegral X.left] [Smooth X.hom] (p : ℤ) :
    F^p Ω•(X) ⟶ Ω•(X) :=
  _root_.OAI.Algebra.Homology.StupidTruncation.HomologicalComplex.stupidTruncInclusion Ω•(X) (ComplexShape.embeddingUpIntGE p)

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。给定
整数 `p` 和标量 `c ∈ ℂ`，这个自同态以 `c` 乘复形 `F^p
Ω^•` 中的形式。该复形由次数至少为 `p` 的全纯形式组成，在更低次数上为零。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamComplexScalar [IsIntegral X.left] [Smooth X.hom]
    (p : ℤ) (c : ℂ) :
    F^p Ω•(X) ⟶ F^p Ω•(X) :=
  HomologicalComplex.stupidTruncMap
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt X c)
    (ComplexShape.embeddingUpIntGE p)

/-- 滤过复形上的复数标量乘法与其到完整 de Rham 复形的
包含映射可交换。 -/
lemma hodgeFilteredDeRhamComplexScalar_comp_inclusion
    [IsIntegral X.left] [Smooth X.hom] (p : ℤ) (c : ℂ) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamComplexScalar X p c ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamInclusion X p =
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamInclusion X p ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt X c :=
  _root_.OAI.Algebra.Homology.StupidTruncation.HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion
    (ComplexShape.embeddingUpIntGE p)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.scalarHolomorphicDeRhamComplexInt X c)

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。给定
整数 `p` 和 `n`，这里的 `ℍ^n(X(ℂ); F^p Ω^•)` 是将全纯 de Rham 复形中
形式次数低于 `p` 的项替换为零后所得复形的超上同调。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.FilteredDeRhamHypercohomology [IsIntegral X.left] [Smooth X.hom]
    (p n : ℤ) : Type 1 :=
  ℍ^n(X; F^p Ω•(X))

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。给定
整数 `p` 和 `n`，将次数至少为 `p` 的全纯形式嵌入完整 de Rham 复形，
即诱导出映射 `ℍ^n(X(ℂ); F^p Ω^•) → H_dR^n(X)`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.filteredToDeRhamCohomology [IsIntegral X.left] [Smooth X.hom] (p n : ℤ) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.FilteredDeRhamHypercohomology X p n →+ H_dR^n(X) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamInclusion X p) n

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。第 `p` 级
Hodge 滤过在次数 `n` 处是加法子群 `F^p H_dR^n(X)`，即映射
`ℍ^n(X(ℂ); F^p Ω^•) → ℍ^n(X(ℂ); Ω^•)` 的像。源复形保留次数
至少为 `p` 的全纯形式，在更低次数上为零。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration [IsIntegral X.left] [Smooth X.hom] (p n : ℤ) :
    AddSubgroup H_dR^n(X) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.filteredToDeRhamCohomology X p n).range

/-- Hodge 滤过在任意复数标量乘法下稳定。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration_complex_smul_mem [IsIntegral X.left] [Smooth X.hom]
    (p n : ℤ) (c : ℂ) {α : H_dR^n(X)}
    (hα : α ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration X p n) :
    c • α ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration X p n := by
  rcases hα with ⟨β, rfl⟩
  refine ⟨_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFilteredDeRhamComplexScalar X p c) n β, ?_⟩
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRham_complex_smul_eq]
  unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.filteredToDeRhamCohomology
  rw [← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply, ← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply]
  rw [hodgeFilteredDeRhamComplexScalar_comp_inclusion]

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。复线性
子空间 `F^p H_dR^n(X)` 是如下包含映射在 `n` 次超上同调上所诱导映射的像，
该包含映射将次数至少为 `p` 的全纯形式嵌入完整 de Rham 复形。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltrationComplexSubmodule [IsIntegral X.left] [Smooth X.hom]
    (p n : ℤ) : Submodule ℂ H_dR^n(X) where
  carrier := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration X p n
  zero_mem' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration X p n).zero_mem
  add_mem' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration X p n).add_mem
  smul_mem' := fun c _ h => _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration_complex_smul_mem X p n c h

@[inherit_doc _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltrationComplexSubmodule]
scoped notation:max "F^" p:max " H_dR^" n:max "(" X ")" =>
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltrationComplexSubmodule X p n

/-! ### 复共轭与 `(p,p)` 部分

共轭不是 `ℂ` 线性的，因此让它作用在常值层 `ℂ` 上，再通过常值层与全纯
de Rham 复形之间的比较同构转移这一作用，而不直接作用在该复形上。随后将 `(p,q)` 分量
*定义*为 `F^p ⊓ conj F^q`，无需使用 Hodge 分解定理。 -/

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。这个
加法群同构 `H^n(X(ℂ); ℂ) ≃ H_dR^n(X)` 由复数常值层到全纯
de Rham 复形的包含映射诱导。根据全纯 Poincaré 引理，
该包含映射是拟同构。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv [IsIntegral X.left] [Smooth X.hom] (n : ℤ) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.ComplexConstantCohomology X n ≃+ H_dR^n(X) :=
  { _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamEquiv X n with
    map_add' := fun α β ↦ by
      change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt X) n (α + β) =
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt X) n α +
          _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt X) n β
      exact map_add _ α β }

lemma complexConstantCohomologyDeRhamAddEquiv_apply [IsIntegral X.left] [Smooth X.hom]
    (n : ℤ) (α : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.ComplexConstantCohomology X n) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n α =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt X) n α :=
  rfl

/-- 比较同构将常值层上的标量作用转化为 de Rham 复形上的标量作用。 -/
lemma complexConstantCohomologyDeRhamAddEquiv_scalar [IsIntegral X.left] [Smooth X.hom]
    (n : ℤ) (c : ℂ) (β : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.ComplexConstantCohomology X n) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarComplexInt X c) n β) =
      c • _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n β := by
  rw [complexConstantCohomologyDeRhamAddEquiv_apply,
    complexConstantCohomologyDeRhamAddEquiv_apply,
    ← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply, ← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.constantsToHolomorphicDeRhamComplexInt_scalar,
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRham_complex_smul_eq]

/-- 比较同构的逆将 de Rham 复形上的标量作用转回常值层上的标量作用。 -/
lemma complexConstantCohomologyDeRhamAddEquiv_symm_scalar [IsIntegral X.left] [Smooth X.hom]
    (n : ℤ) (c : ℂ) (α : H_dR^n(X)) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n).symm (c • α) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarComplexInt X c) n
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n).symm α) := by
  apply (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n).injective
  rw [AddEquiv.apply_symm_apply, complexConstantCohomologyDeRhamAddEquiv_scalar,
    AddEquiv.apply_symm_apply]

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。
`H_dR^n(X)` 的这个加法群自同态是通过 `H^n(X(ℂ); ℂ) ≃
H_dR^n(X)` 转移而来的复共轭。在常值层上同调上，共轭由对局部
常值系数函数取共轭诱导。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj [IsIntegral X.left] [Smooth X.hom] (n : ℤ) :
    H_dR^n(X) →+ H_dR^n(X) :=
  ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n).toAddMonoidHom).comp
    ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.conjConstantComplexSheafComplexInt X) n).comp
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n).symm.toAddMonoidHom)

lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj_apply [IsIntegral X.left] [Smooth X.hom] (n : ℤ) (α : H_dR^n(X)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj X n α =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap X (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.conjConstantComplexSheafComplexInt X) n
          ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexConstantCohomologyDeRhamAddEquiv X n).symm α)) :=
  rfl

/-- de Rham 超上同调上的共轭是共轭线性的。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj_smul [IsIntegral X.left] [Smooth X.hom] (n : ℤ) (c : ℂ) (α : H_dR^n(X)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj X n (c • α) = (starRingEnd ℂ) c • _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj X n α := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj_apply, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj_apply,
    complexConstantCohomologyDeRhamAddEquiv_symm_scalar,
    ← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexScalarComplexInt_comp_conj,
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hypercohomologyMap_comp_apply, complexConstantCohomologyDeRhamAddEquiv_scalar]

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。将常值复系数的
共轭作用经 `H^n(X(ℂ); ℂ) ≃ H_dR^n(X)` 转移，便得到 de Rham 上同调的
这个共轭线性自同态。它将 `c α` 映为 `conj(c) conj(α)`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConjSemilinear [IsIntegral X.left] [Smooth X.hom] (n : ℤ) :
    H_dR^n(X) →ₛₗ[starRingEnd ℂ] H_dR^n(X) where
  toFun := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj X n
  map_add' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj X n).map_add
  map_smul' := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConj_smul X n

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。
次数 `n` 处的共轭 Hodge 滤过由复共轭落在
`F^p H_dR^n(X)` 中的类组成。这里 `F^p` 是次数至少为
`p` 的全纯形式的超上同调之像，而共轭作用由常值复系数上的共轭转移而来。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.conjHodgeFiltrationComplexSubmodule [IsIntegral X.left] [Smooth X.hom]
    (p n : ℤ) : Submodule ℂ H_dR^n(X) :=
  (F^p H_dR^n(X)).comap (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.deRhamConjSemilinear X n)

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。
`H_dR^n(X)` 的这个复线性子空间是 `F^p ∩ conjugate(F^q)`，其中 `F^r` 是
次数至少为 `r` 的全纯形式的超上同调之像。共轭作用来自常值
复系数上的共轭。当 `X` 为射影概形且 `p + q = n` 时，这就是
`(p,q)` 型 Hodge 分量。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgePiece [IsIntegral X.left] [Smooth X.hom] (p q n : ℤ) :
    Submodule ℂ H_dR^n(X) :=
  F^p H_dR^n(X) ⊓ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.conjHodgeFiltrationComplexSubmodule X q n

/-- 设 `X` 为 `ℂ` 上的光滑整概形，并赋予 `X(ℂ)` 解析拓扑。给定一个域
`K` 到 `ℂ` 的嵌入和自然数 `p`，这里取 `H^{2p}(X(ℂ); K)` 中满足如下条件的类，
即其 de Rham 像属于 `F^p ∩ conjugate(F^p)`。滤过 `F^p` 是
次数至少为 `p` 的全纯形式的超上同调之像。共轭作用由
对常值复系数取共轭诱导。当 `X` 为射影概形时，该交集就是 Hodge 分解中
`(p,p)` 型的分量。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeClasses [IsIntegral X.left] [Smooth X.hom] (p : ℕ) :
    Submodule K (H^(2 * p)(X; K)) :=
  ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgePiece X p p (2 * p : ℕ)).restrictScalars K).comap
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomologyLinear K X (2 * p))

/-- `Hdg^p(f; K)` 是余维为 `p`、系数取值于 `K` 的 Hodge 类所成的空间。

文献中用 `Hdg^p(X.left)` 表示仅依赖于簇 `X.left` 的这一空间，这里则用结构态射
`f` 表示该簇，并明确写出系数域。 -/
scoped notation:max "Hdg^" p:max "(" f "; " K ")" => _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeClasses K f p

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Hodge.Filtration

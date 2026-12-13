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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify

namespace OAI.AlgebraicTopology.Singular.SheafChain

/-!
# 相对奇异链层复形

本文件构造相对奇异链复形的预层
`U ↦ C_*(X, X ∖ U; R)`。对于 `V ⊆ U`，限制映射是由
`X` 的恒等映射和包含映射 `X ∖ U ⊆ X ∖ V` 诱导的相对链映射。逐次层化得到
加法层复形，再通过分次嵌入 `n ↦ -n` 得到
以整数为指标的上链复形。

概念模型取自下列文献所述的相对奇异链的层化，见
Baumann--Kamnitzer--Knutson，*Mirković--Vilonen 基与 Duistermaat--Heckman 测度*，
§5.1，第 24 页，<https://irma.math.unistra.fr/~baumann/mvbasis.pdf>. 未复制任何外部代码。
层化的实现沿用已有的 `Singular.Sheaf.Cochain` 模块。

这是一个具体的对偶化复形候选。验证其对偶化性质、
将其与例外拉回等同、构造定向拟同构、逐茎计算局部
同调，以及将其超上同调与内蕴 Borel--Moore 同调等同，
都是各自独立的任务。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace

universe u

section
section

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- 把开集 `U` 映到空间对 `(X, X ∖ U)` 的反变函子。 -/
def openComplementPairFunctor : (Opens X)ᵒᵖ ⥤ TopPair.{u} where
  obj U := TopPair.ofSubset (U.unop : Set X)ᶜ
  map i := _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.supportInclusionPairMap X (leOfHom i.unop)
  map_id U := _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.supportInclusionPairMap_rfl X (U.unop : Set X)
  map_comp i j :=
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.supportInclusionPairMap_trans X (leOfHom j.unop) (leOfHom i.unop)

/-- 设 `X` 为拓扑空间，`R` 为交换环。这个函子将开集 `U ⊆ X` 映到
相对奇异链复形 `C_*(X,X \ U;R) = C_*(X;R)/C_*(X \ U;R)`。对于 `V ⊆ U`，
限制映射是由 `X \ U ⊆ X \ V` 诱导的商映射。 -/
def openRelativeSingularChainComplexFunctor :
    (Opens X)ᵒᵖ ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  openComplementPairFunctor X ⋙ _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R

/-- 空间对 `(X, X ∖ U)` 的 `n` 次相对链，仅忘掉其标量作用结构。 -/
def singularChainPresheaf (n : ℕ) : TopCat.Presheaf AddCommGrpCat.{u} X :=
  openRelativeSingularChainComplexFunctor R X ⋙
    HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) n ⋙
    forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

/-- 限制映射由补集的包含映射诱导。 -/
@[simp] lemma singularChainPresheaf_map {U V : Opens X} (i : V ⟶ U) (n : ℕ) :
    (singularChainPresheaf R X n).map i.op =
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        (((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map
          (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.supportInclusionPairMap X (leOfHom i))).f n) :=
  rfl

/-- 相对链预层中的奇异边界算子。 -/
def singularChainBoundary (n : ℕ) :
    singularChainPresheaf R X (n + 1) ⟶ singularChainPresheaf R X n where
  app U := (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
    (((openRelativeSingularChainComplexFunctor R X).obj U).d (n + 1) n)
  naturality {U V} i := by
    exact congrArg ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map)
      (((openRelativeSingularChainComplexFunctor R X).map i).comm (n + 1) n)

/-- 两个相邻的相对奇异边界算子的复合为零。 -/
lemma singularChainBoundary_comp (n : ℕ) :
    singularChainBoundary R X (n + 1) ≫ singularChainBoundary R X n = 0 :=
  NatTrans.ext (funext fun U ↦ congrArg ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map)
    (((openRelativeSingularChainComplexFunctor R X).obj U).d_comp_d (n + 2) (n + 1) n))

/-- 将相对奇异链复形视为加法预层复形。 -/
def singularChainPresheafComplex : ChainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℕ :=
  ChainComplex.of (singularChainPresheaf R X) (singularChainBoundary R X)
    (singularChainBoundary_comp R X)

@[simp] lemma singularChainPresheafComplex_d (n : ℕ) :
    (singularChainPresheafComplex R X).d (n + 1) n = singularChainBoundary R X n := by
  simp [singularChainPresheafComplex]

/-- 次数为 `n` 的相对奇异链层。 -/
def singularChainSheaf (n : ℕ) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (singularChainPresheaf R X n)

/-- 层化后的相对奇异边界算子。 -/
def singularChainSheafBoundary (n : ℕ) :
    singularChainSheaf R X (n + 1) ⟶ singularChainSheaf R X n :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (singularChainBoundary R X n)

/-- 设 `X` 为拓扑空间，`R` 为交换环。这个阿贝尔群层的链复形
由在每个非负次数上层化预层 `U ↦ C_*(X,X
\ U;R)` 得到。其边界算子由奇异单纯形各面的交错和诱导。 -/
def singularChainSheafComplex : ChainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (singularChainPresheafComplex R X)

@[simp] lemma singularChainSheafComplex_d (n : ℕ) :
    (singularChainSheafComplex R X).d (n + 1) n = singularChainSheafBoundary R X n := by
  change (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    ((singularChainPresheafComplex R X).d (n + 1) n) = _
  rw [singularChainPresheafComplex_d]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- 设 `X` 为拓扑空间，`R` 为交换环。这个链映射将预层
复形 `U ↦ C_*(X,X \ U;R)` 映到将其逐次层化后所得的
底预层复形。在每个次数上，它都把相对链映到由该链
局部表示的截面。 -/
def singularChainSheafificationUnit :
    singularChainPresheafComplex R X ⟶
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (singularChainSheafComplex R X) where
  f n := toSheafify (Opens.grothendieckTopology X) (singularChainPresheaf R X n)
  comm' i j hij := by
    obtain rfl := hij
    rw [Functor.mapHomologicalComplex_obj_d, singularChainPresheafComplex_d,
      singularChainSheafComplex_d]
    dsimp [singularChainSheafBoundary, singularChainSheaf]
    exact (toSheafify_naturality (Opens.grothendieckTopology X)
      (singularChainBoundary R X j)).symm

/-- 在任何次数上，层化都不改变相对链预层的茎。 -/
instance singularChainSheafificationUnit_stalk_isIso (x : X) (n : ℕ) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((singularChainSheafificationUnit R X).f n)) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
    (singularChainPresheaf R X n)

/-- 采用上同调分次约定的层化相对奇异链模型，
同调次数 `n` 对应上同调次数 `-n`，正次项均为零。 -/
def singularChainSheafCochainComplex : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ :=
  (singularChainSheafComplex R X).extend ComplexShape.embeddingDownNat

/-- 整数分次的链层在正次数上没有非零项。 -/
instance singularChainSheafCochainComplex_isStrictlyLE :
    (singularChainSheafCochainComplex R X).IsStrictlyLE 0 := by
  unfold singularChainSheafCochainComplex
  infer_instance

end
end

end

end OAI.AlgebraicTopology.Singular.SheafChain

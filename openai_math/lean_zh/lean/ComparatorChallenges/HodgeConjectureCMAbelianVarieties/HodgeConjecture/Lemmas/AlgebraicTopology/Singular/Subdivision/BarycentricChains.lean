/-
Copyright 2026 Paul Lezeau and The Formal Conjectures Authors.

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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.Basic

namespace OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可协议。

# 低维重心细分基本链

本文件构造重心细分链算子的最初几个分量。
构造从 `sd Δ[0]` 中由单点链表示的顶点出发，
利用 Yoneda 自然性为单纯集的每个顶点指定相应的细分后顶点。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits PartialOrder Simplicial

section
section

/-- 将单点集视为一条非空有限链。 -/
noncomputable def nonemptyFiniteChainSingleton
    {X : Type*} [LinearOrder X] (x : X) : NonemptyFiniteChains X where
  finset := {x}
  comparable := by simp

@[simp]
theorem nonemptyFiniteChainSingleton_finset
    {X : Type*} [LinearOrder X] (x : X) :
    (nonemptyFiniteChainSingleton x).finset = {x} :=
  rfl

/-- 将线性序中的一个指定非空有限子集视为有限链。 -/
noncomputable def nonemptyFiniteChainOfFinset
    {X : Type*} [LinearOrder X] (s : Finset X) (hs : s.Nonempty) :
    NonemptyFiniteChains X where
  finset := s
  nonempty := hs
  comparable a b := le_total a b

/-- `Δ[0]` 的细分模型中由其单顶点链表示的顶点。 -/
noncomputable def subdividedZeroSimplexVertex :
    (SimplexCategory.sd.{0}.obj (SimplexCategory.mk 0)).obj
      (Opposite.op (SimplexCategory.mk 0)) :=
  ComposableArrows.mk₀ (nonemptyFiniteChainSingleton (ULift.up (0 : Fin 1)))

/-- Mathlib 的左 Kan 延拓模型 `sd Δ[0]` 中的相应顶点。 -/
noncomputable def subdividedStandardZeroVertex :
    (SSet.sd.obj (Δ[0] : SSet.{0})).obj
      (Opposite.op (SimplexCategory.mk 0)) :=
  SSet.stdSimplex.sdIso.inv.app (SimplexCategory.mk 0) |>.app _
    subdividedZeroSimplexVertex

/-- 单纯集的每个顶点都确定了细分后相应的典范顶点。 -/
noncomputable def barycentricSubdivisionVertex
    (X : SSet.{0}) (x : X.obj (Opposite.op (SimplexCategory.mk 0))) :
    (SSet.sd.obj X).obj (Opposite.op (SimplexCategory.mk 0)) :=
  (SSet.sd.map (SSet.yonedaEquiv.symm x)).app _ subdividedStandardZeroVertex

/-- 末顶点映射将 `Δ[0]` 的典范细分顶点送至
它的唯一顶点。 -/
theorem subdivisionLastVertex_subdividedStandardZeroVertex :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app (Δ[0] : SSet.{0})).app _
        subdividedStandardZeroVertex =
      SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk 0)) := by
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- 在顶点上，末顶点映射是重心细分的左逆。 -/
theorem subdivisionLastVertex_barycentricSubdivisionVertex
    (X : SSet.{0}) (x : X.obj (Opposite.op (SimplexCategory.mk 0))) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app X).app _ (barycentricSubdivisionVertex X x) = x := by
  let f : (Δ[0] : SSet.{0}) ⟶ X := SSet.yonedaEquiv.symm x
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.naturality f)
    (Opposite.op (SimplexCategory.mk 0))) subdividedStandardZeroVertex
  change (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app X).app _
      ((SSet.sd.map f).app _ subdividedStandardZeroVertex) =
    f.app _ ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app (Δ[0] : SSet.{0})).app _
      subdividedStandardZeroVertex) at hx
  rw [subdivisionLastVertex_subdividedStandardZeroVertex] at hx
  change (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app X).app _
      ((SSet.sd.map f).app _ subdividedStandardZeroVertex) = x
  rw [hx]
  change X.map (𝟙 (Opposite.op (SimplexCategory.mk 0))) x = x
  simp

/-- 整系数单纯链上重心细分的零次分量。 -/
noncomputable def barycentricSubdivisionChainMapZero (X : SSet.{0}) :
    (X.chainComplex (AddCommGrpCat.of ℤ)).X 0 ⟶
      ((SSet.sd.obj X).chainComplex (AddCommGrpCat.of ℤ)).X 0 :=
  Sigma.desc (fun x ↦ (SSet.sd.obj X).ιChainComplex
    (barycentricSubdivisionVertex X x))

@[reassoc (attr := simp)]
theorem iota_barycentricSubdivisionChainMapZero
    (X : SSet.{0}) (x : X.obj (Opposite.op (SimplexCategory.mk 0))) :
    X.ιChainComplex x ≫ barycentricSubdivisionChainMapZero X =
      (SSet.sd.obj X).ιChainComplex (barycentricSubdivisionVertex X x) := by
  apply Sigma.ι_comp_desc

/-- 在零次，先作重心细分再施以末顶点映射，恰得恒等映射。 -/
theorem barycentricSubdivisionChainMapZero_comp_lastVertex
    (X : SSet.{0}) :
    barycentricSubdivisionChainMapZero X ≫
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f 0 =
      𝟙 ((X.chainComplex (AddCommGrpCat.of ℤ)).X 0) := by
  apply X.chainComplex_hom_ext
  intro x
  rw [← Category.assoc, iota_barycentricSubdivisionChainMapZero]
  change (SSet.sd.obj X).ιChainComplex (barycentricSubdivisionVertex X x) ≫
      (SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app X)
        (AddCommGrpCat.of ℤ)).f 0 = _
  rw [SSet.ι_chainComplexMap_f,
    subdivisionLastVertex_barycentricSubdivisionVertex]
  simp

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains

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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.CoverSmall
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision

namespace OAI.AlgebraicTopology.Singular.SubdivisionBasic

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可协议。

# 单纯细分的末顶点映射

Mathlib 将重心细分定义为左 Kan 延拓，但目前尚未包含
经典的末顶点自然变换。本文件从该构造的源头，即有限偏序集入手，
将一条非空有限链送至其最大顶点。取最大元的映射是单调的，
且关于有限线性序之间的单调映射具有自然性，因此取神经便得到
细分后的标准单纯形上的末顶点映射。
-/

section

noncomputable section

open _root_.CategoryTheory PartialOrder

section
section

universe u

/-- 将线性序中的非空有限链送至其最大元所得的映射是单调的。 -/
noncomputable def nonemptyFiniteChainMaximum (X : Type*) [LinearOrder X] :
    NonemptyFiniteChains X →o X where
  toFun A := A.finset.max' A.nonempty
  monotone' A _ h := Finset.max'_subset A.nonempty h

@[simp]
theorem nonemptyFiniteChainMaximum_apply
    {X : Type*} [LinearOrder X] (A : NonemptyFiniteChains X) :
    nonemptyFiniteChainMaximum X A = A.finset.max' A.nonempty :=
  rfl

/-- 取最大元与有限线性序之间的单调映射可交换。 -/
theorem nonemptyFiniteChainMaximum_map
    {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (f : X →o Y) (A : NonemptyFiniteChains X) :
    nonemptyFiniteChainMaximum Y (A.map f) = f (nonemptyFiniteChainMaximum X A) := by
  rw [nonemptyFiniteChainMaximum_apply, nonemptyFiniteChainMaximum_apply]
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (NonemptyFiniteChains.mem_map_iff A f y).1 hy
    exact f.monotone (Finset.le_max' A.finset x hx)
  · apply Finset.le_max'
    exact (NonemptyFiniteChains.mem_map_iff A f _).2
      ⟨A.finset.max' A.nonempty, A.finset.max'_mem A.nonempty, rfl⟩

/-- 从标准单纯形的顶点偏序集中的链取最大顶点的态射。 -/
noncomputable def simplexSubdivisionMaximum (n : SimplexCategory) :
    (SimplexCategory.toPartOrd.{u} ⋙ PartOrd.nonemptyFiniteChainsFunctor).obj n ⟶
      SimplexCategory.toPartOrd.{u}.obj n :=
  PartOrd.ofHom
    (nonemptyFiniteChainMaximum (ULift.{u} (Fin (n.len + 1))))

/-- 取最大顶点关于单纯形范畴的态射具有自然性。 -/
noncomputable def simplexSubdivisionMaximumNatTrans :
    SimplexCategory.toPartOrd.{u} ⋙ PartOrd.nonemptyFiniteChainsFunctor ⟶
      SimplexCategory.toPartOrd.{u} where
  app := simplexSubdivisionMaximum
  naturality := by
    intro n m f
    apply PartOrd.ext
    intro A
    rw [PartOrd.comp_apply, PartOrd.comp_apply]
    change NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) at A
    change nonemptyFiniteChainMaximum (ULift.{u} (Fin (m.len + 1)))
        (A.map (SimplexCategory.toPartOrd.{u}.map f).hom) =
      (SimplexCategory.toPartOrd.{u}.map f).hom
        (nonemptyFiniteChainMaximum (ULift.{u} (Fin (n.len + 1))) A)
    exact nonemptyFiniteChainMaximum_map _ A

/-- 将标准单纯形逐对象地与其顶点序的神经等同，
这一等同在单纯形范畴中具有自然性。 -/
noncomputable def standardSimplexNerveIso :
    SSet.stdSimplex.{u} ≅
      SimplexCategory.toPartOrd.{u} ⋙ PartOrd.nerveFunctor :=
  NatIso.ofComponents (fun n ↦ SSet.stdSimplex.isoNerve n.len) fun _ ↦ rfl

/-- 从标准单纯形的细分模型到标准单纯形的末顶点映射。 -/
noncomputable def simplexSubdivisionLastVertex :
    SimplexCategory.sd.{u} ⟶ SSet.stdSimplex.{u} :=
  Functor.whiskerRight simplexSubdivisionMaximumNatTrans PartOrd.nerveFunctor ≫
    standardSimplexNerveIso.inv

/-- 将末顶点映射的余域取为左 Kan 延拓的泛性质
所要求的余域。 -/
noncomputable def simplexSubdivisionLastVertexExtension :
    SimplexCategory.sd.{u} ⟶
      SSet.stdSimplex.{u} ⋙ Functor.id SSet.{u} :=
  simplexSubdivisionLastVertex ≫
    (Functor.rightUnitor SSet.stdSimplex.{u}).inv

/-- 由定义单纯细分的左 Kan 延拓的泛性质得到的
整体末顶点自然变换 `sd X ⟶ X`。 -/
noncomputable def subdivisionLastVertex :
    SSet.sd.{u} ⟶ Functor.id SSet.{u} :=
  SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.inv
    (Functor.id SSet.{u})
    simplexSubdivisionLastVertexExtension

/-- 在细分后的标准单纯形上，整体末顶点映射的限制就是
上述取最大顶点的构造。 -/
theorem subdivisionLastVertex_standardSimplex (n : SimplexCategory) :
    SSet.stdSimplex.sdIso.inv.app n ≫
        (subdivisionLastVertex.{u}.app (SSet.stdSimplex.obj n)) =
      simplexSubdivisionLastVertex.{u}.app n :=
  SSet.sd.descOfIsLeftKanExtension_fac_app SSet.stdSimplex.sdIso.inv
    (Functor.id SSet.{u}) simplexSubdivisionLastVertexExtension n

/-- 由单纯集的末顶点映射诱导的链映射。 -/
noncomputable def subdivisionLastVertexChainMap (X : SSet.{0}) :
    (SSet.sd.obj X).chainComplex (AddCommGrpCat.of ℤ) ⟶
      X.chainComplex (AddCommGrpCat.of ℤ) :=
  SSet.chainComplexMap (subdivisionLastVertex.app X) (AddCommGrpCat.of ℤ)

/-- 末顶点链映射关于单纯集具有自然性。 -/
@[reassoc]
theorem subdivisionLastVertexChainMap_naturality
    {X Y : SSet.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap (SSet.sd.map f) (AddCommGrpCat.of ℤ) ≫
        subdivisionLastVertexChainMap Y =
      subdivisionLastVertexChainMap X ≫
        SSet.chainComplexMap f (AddCommGrpCat.of ℤ) := by
  change
    ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
          (SSet.sd.map f) ≫
        ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
          (subdivisionLastVertex.app Y) =
      ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
          (subdivisionLastVertex.app X) ≫
        ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map f
  rw [← Functor.map_comp, ← Functor.map_comp, subdivisionLastVertex.naturality]
  rfl

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionBasic

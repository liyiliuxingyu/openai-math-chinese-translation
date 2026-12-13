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
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic

namespace OAI.AlgebraicTopology.Singular.ExcisionCoverSmall

open _root_.AlgebraicTopology

/-!
本模块移植自 Paul Lezeau 在以下拉取请求中提供的相应文件，
即 `sphere-six-complex` 的拉取请求 #49，遵循 Apache-2.0 许可证。

# 用于切除定理的小奇异链

本文件构造奇异同调切除论证在链层面的第一步。给定空间的一个
子集族，小奇异子复形由可经该族某一成员分解的奇异单纯形
组成。其链复形通过典范单态射映入
完整的奇异链复形，各覆盖成员诱导的链映射均经此子复形分解。

经典细分定理表明，对开覆盖而言，该包含映射是链同伦
等价。下文的定义使用 mathlib 的 `HomotopyEquiv`
接口陈述这一步，并证明其全部同调推论。Mathlib 目前的单纯细分函子
尚未提供末顶点映射、细分链映射及后者到恒等映射的链同伦，
因此仍无法从库中的基本构造推出该定理。
-/

section

noncomputable section

open _root_.AlgebraicTopology _root_.CategoryTheory _root_.CategoryTheory.Limits Set

section
section

/-- 拓扑空间范畴中对象的整系数奇异链。 -/
abbrev IntegralSingularChainComplexObj (X : TopCat) :
    ChainComplex AddCommGrpCat ℕ :=
  ((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj X

/-- 连续映射诱导的奇异链映射。 -/
noncomputable def integralSingularChainMapObj {X Y : TopCat} (i : X ⟶ Y) :
    IntegralSingularChainComplexObj X ⟶ IntegralSingularChainComplexObj Y :=
  ((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map i

section SmallChains

variable {ι : Type} (X : TopCat) (U : ι → Set X)

/-- 拓扑子空间在范畴中的包含态射。 -/
noncomputable def topologicalSubsetInclusion (s : Set X) :
    TopCat.of s ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- 可经 `U` 的某一成员分解的奇异单纯形。 -/
noncomputable def coverSmallSingularSubcomplex :
    (TopCat.toSSet.obj X).Subcomplex :=
  ⨆ j, SSet.Subcomplex.range
    (TopCat.toSSet.map (topologicalSubsetInclusion X (U j)))

theorem mem_coverSmallSingularSubcomplex_iff
    {n : SimplexCategoryᵒᵖ} (x : (TopCat.toSSet.obj X).obj n) :
    x ∈ (coverSmallSingularSubcomplex X U).obj n ↔
      ∃ j, x ∈ (SSet.Subcomplex.range
        (TopCat.toSSet.map (topologicalSubsetInclusion X (U j)))).obj n := by
  simp [coverSmallSingularSubcomplex]

/-- 属于该集合恰好意味着该奇异单纯形是某个覆盖成员中的单纯形
的像。 -/
theorem mem_coverSmallSingularSubcomplex_iff_exists_preimage
    {n : SimplexCategoryᵒᵖ} (x : (TopCat.toSSet.obj X).obj n) :
    x ∈ (coverSmallSingularSubcomplex X U).obj n ↔
      ∃ (j : ι) (y : (TopCat.toSSet.obj (TopCat.of (U j))).obj n),
        (TopCat.toSSet.map (topologicalSubsetInclusion X (U j))).app n y = x := by
  simp [mem_coverSmallSingularSubcomplex_iff, Subfunctor.range_obj]

/-- 相对于给定覆盖的小奇异单纯集上的整系数链。 -/
noncomputable abbrev CoverSmallIntegralSingularChainComplex :
    ChainComplex AddCommGrpCat ℕ :=
  (coverSmallSingularSubcomplex X U : SSet).chainComplex (AddCommGrpCat.of ℤ)

/-- 从属于给定覆盖的整系数小奇异链到全体整系数奇异链的包含映射。 -/
noncomputable def coverSmallIntegralSingularChainInclusion :
    CoverSmallIntegralSingularChainComplex X U ⟶ IntegralSingularChainComplexObj X :=
  SSet.chainComplexMap (coverSmallSingularSubcomplex X U).ι (AddCommGrpCat.of ℤ)

instance coverSmallIntegralSingularChainInclusion_mono :
    Mono (coverSmallIntegralSingularChainInclusion X U) := by
  dsimp [coverSmallIntegralSingularChainInclusion, SSet.chainComplexMap,
    SSet.chainComplexFunctor]
  apply +allowSynthFailures Functor.map_mono

/-- 每个覆盖成员的奇异集到整个空间的奇异集的映射都经小奇异子复形分解。 -/
noncomputable def coverMemberToSmallSingularSet (j : ι) :
    TopCat.toSSet.obj (TopCat.of (U j)) ⟶ coverSmallSingularSubcomplex X U :=
  SSet.Subcomplex.lift
    (TopCat.toSSet.map (topologicalSubsetInclusion X (U j)))
    ((le_iSup (fun k ↦ SSet.Subcomplex.range
      (TopCat.toSSet.map (topologicalSubsetInclusion X (U k)))) j))

@[reassoc (attr := simp)]
theorem coverMemberToSmallSingularSet_comp_inclusion (j : ι) :
    coverMemberToSmallSingularSet X U j ≫ (coverSmallSingularSubcomplex X U).ι =
      TopCat.toSSet.map (topologicalSubsetInclusion X (U j)) :=
  SSet.Subcomplex.lift_ι _ _

/-- 从覆盖成员的链到小奇异链的链映射。 -/
noncomputable def coverMemberToSmallIntegralSingularChains (j : ι) :
    IntegralSingularChainComplexObj (TopCat.of (U j)) ⟶
      CoverSmallIntegralSingularChainComplex X U :=
  SSet.chainComplexMap (coverMemberToSmallSingularSet X U j) (AddCommGrpCat.of ℤ)

/-- 来自覆盖成员的链以相容的方式经小链的包含映射分解。 -/
@[reassoc]
theorem coverMemberToSmallIntegralSingularChains_comp_inclusion (j : ι) :
    coverMemberToSmallIntegralSingularChains X U j ≫
        coverSmallIntegralSingularChainInclusion X U =
      integralSingularChainMapObj (topologicalSubsetInclusion X (U j)) := by
  change
    ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
        (coverMemberToSmallSingularSet X U j) ≫
      ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
        (coverSmallSingularSubcomplex X U).ι =
      ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
        (TopCat.toSSet.map (topologicalSubsetInclusion X (U j)))
  rw [← Functor.map_comp, coverMemberToSmallSingularSet_comp_inclusion]

end SmallChains


end
end

end
end

end OAI.AlgebraicTopology.Singular.ExcisionCoverSmall

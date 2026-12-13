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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.Affine

import Mathlib.Algebra.Homology.HomologicalComplexLimits

namespace OAI.AlgebraicTopology.Singular.SubdivisionAffineSmall

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可证。

# 从属于覆盖的奇异小链上的仿射细分

单纯形的仿射重心细分只涉及对该单纯形作前复合。因此，
若单纯形经由覆盖的某个成员分解，细分所得单纯形便仍全部落在该成员内。
本文件利用这一像保持性质构造小链复形的自同态，
并证明它与到全体奇异链的包含映射相容。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Set

section
section

variable {iota : Type} (X : TopCat) (U : iota → Set X)

/-- 为从属于覆盖的小单纯形选定一个覆盖成员，使该单纯形可经由它分解。 -/
noncomputable def coverSmallSimplexPreimageIndex
    {n : SimplexCategoryᵒᵖ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).obj n) : iota :=
  ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff_exists_preimage X U x.1).mp x.2).choose

/-- 将从属于覆盖的小单纯形提升到选定的覆盖成员中所得的一个选定提升。 -/
noncomputable def coverSmallSimplexPreimage
    {n : SimplexCategoryᵒᵖ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).obj n) :
    (TopCat.toSSet.obj
      (TopCat.of (U (coverSmallSimplexPreimageIndex X U x)))).obj n :=
  ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff_exists_preimage X U x.1).mp
    x.2).choose_spec.choose

/-- 选定的提升映回后即得到原来的环境空间中的奇异单纯形。 -/
theorem coverSmallSimplexPreimage_spec
    {n : SimplexCategoryᵒᵖ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).obj n) :
    (TopCat.toSSet.map
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X
        (U (coverSmallSimplexPreimageIndex X U x)))).app n
        (coverSmallSimplexPreimage X U x) = x.1 :=
  ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff_exists_preimage X U x.1).mp
    x.2).choose_spec.choose_spec

/-- 对小链的一个生成元在覆盖的某个成员中作仿射细分，再映回
小链复形。 -/
noncomputable def coverSmallAffineSubdivisionSimplexChain
    (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).obj
      (Opposite.op (SimplexCategory.mk n))) :
    AddCommGrpCat.of ℤ ⟶
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).X n :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain
      (TopCat.of (U (coverSmallSimplexPreimageIndex X U x))) n
      (coverSmallSimplexPreimage X U x) ≫
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverMemberToSmallIntegralSingularChains X U
      (coverSmallSimplexPreimageIndex X U x)).f n

/-- 从属于覆盖的小链上的逐次仿射细分自同态。 -/
noncomputable def coverSmallAffineSubdivisionComponent (n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).X n ⟶
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).X n :=
  Sigma.desc (coverSmallAffineSubdivisionSimplexChain X U n)

@[reassoc (attr := simp)]
theorem iota_coverSmallAffineSubdivisionComponent
    (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).ιChainComplex x ≫
        coverSmallAffineSubdivisionComponent X U n =
      coverSmallAffineSubdivisionSimplexChain X U n x := by
  apply Sigma.ι_comp_desc

/-- 对选定的小链生成元细分后再作包含映射，等同于先作包含映射再在全体链上
进行细分。 -/
theorem coverSmallAffineSubdivisionSimplexChain_comp_inclusion
    (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).obj
      (Opposite.op (SimplexCategory.mk n))) :
    coverSmallAffineSubdivisionSimplexChain X U n x ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain X n x.1 := by
  let j := coverSmallSimplexPreimageIndex X U x
  let y := coverSmallSimplexPreimage X U x
  change (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain
      (TopCat.of (U j)) n y ≫
        (SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverMemberToSmallSingularSet X U j)
          (AddCommGrpCat.of ℤ)).f n) ≫
      (SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U).ι
        (AddCommGrpCat.of ℤ)).f n =
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain X n x.1
  have hcover := congrArg (fun F ↦ F.f n)
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverMemberToSmallIntegralSingularChains_comp_inclusion X U j)
  change (SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverMemberToSmallSingularSet X U j)
        (AddCommGrpCat.of ℤ)).f n ≫
      (SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U).ι
        (AddCommGrpCat.of ℤ)).f n =
    (SSet.chainComplexMap
      (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X (U j)))
      (AddCommGrpCat.of ℤ)).f n at hcover
  rw [Category.assoc, hcover, ← _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain_naturality]
  change _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain X n
      ((TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X (U j))).app _ y) =
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain X n x.1
  rw [show (TopCat.toSSet.map
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X (U j))).app _ y = x.1 from
    coverSmallSimplexPreimage_spec X U x]

/-- 经包含映射后，从属于覆盖的小链上的仿射细分与全体链上的仿射细分一致。 -/
theorem coverSmallAffineSubdivisionComponent_comp_inclusion
    (n : ℕ) :
    coverSmallAffineSubdivisionComponent X U n ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n =
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionComponent X n := by
  change coverSmallAffineSubdivisionComponent X U n ≫
      (SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U).ι
        (AddCommGrpCat.of ℤ)).f n =
    (SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U).ι
      (AddCommGrpCat.of ℤ)).f n ≫
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionComponent X n
  apply (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).chainComplex_hom_ext
  intro x
  rw [← Category.assoc, iota_coverSmallAffineSubdivisionComponent]
  simp only [SSet.ι_chainComplexMap_f_assoc,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.iota_affineSingularSubdivisionComponent]
  exact coverSmallAffineSubdivisionSimplexChain_comp_inclusion X U n x

/-- 从属于覆盖的小链上的仿射细分的各分量与小链的边界映射可交换。 -/
theorem coverSmallAffineSubdivisionComponents_commute
    (n : ℕ) :
    coverSmallAffineSubdivisionComponent X U (n + 1) ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).d (n + 1) n =
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).d (n + 1) n ≫
        coverSmallAffineSubdivisionComponent X U n := by
  let I := SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U).ι
    (AddCommGrpCat.of ℤ)
  let A := coverSmallAffineSubdivisionComponent X U
  let B := _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionComponent X
  have : Mono I := by
    dsimp [I]
    exact _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion_mono X U
  have : Mono (I.f n) := by
    change Mono ((HomologicalComplex.eval AddCommGrpCat
      (ComplexShape.down ℕ) n).map I)
    exact Functor.map_mono (HomologicalComplex.eval AddCommGrpCat
      (ComplexShape.down ℕ) n) I
  have hAI (k : ℕ) : A k ≫ I.f k = I.f k ≫ B k :=
    coverSmallAffineSubdivisionComponent_comp_inclusion X U k
  apply (cancel_mono (I.f n)).mp
  rw [Category.assoc, ← I.comm, ← Category.assoc, hAI, Category.assoc,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionComponents_commute, ← Category.assoc, I.comm,
    Category.assoc, ← hAI, ← Category.assoc]

/-- 将仿射重心细分视为从属于覆盖的小链复形的自同态。 -/
noncomputable def coverSmallAffineSubdivisionChainMap :
    _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U ⟶
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U :=
  ChainComplex.ofHom (coverSmallAffineSubdivisionComponent X U)
    (coverSmallAffineSubdivisionComponents_commute X U)

@[simp]
theorem coverSmallAffineSubdivisionChainMap_f (n : ℕ) :
    (coverSmallAffineSubdivisionChainMap X U).f n =
      coverSmallAffineSubdivisionComponent X U n :=
  rfl

/-- 从属于覆盖的小链上的细分就是全体奇异链上的仿射细分的限制。 -/
theorem coverSmallAffineSubdivisionChainMap_comp_inclusion :
    coverSmallAffineSubdivisionChainMap X U ≫
        _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U =
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact coverSmallAffineSubdivisionComponent_comp_inclusion X U n

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionAffineSmall

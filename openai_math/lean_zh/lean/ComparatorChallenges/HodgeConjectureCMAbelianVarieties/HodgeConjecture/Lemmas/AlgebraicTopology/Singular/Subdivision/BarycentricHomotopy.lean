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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.BarycentricOuterFaces

namespace OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可协议。

# 重心细分的棱柱恒等式

预期重心细分与其后所施的末顶点映射的复合和恒等映射
链同伦。由于单纯链由单纯形自由生成，余下的工作就是
在每个标准单纯形上给出一条彼此相容的棱柱链。本文件单独列出
无环模型方法所需的这一确切恒等式，并在每个单纯集上构造其相应的
逐次自然算子。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits PartialOrder Simplicial

section
section

/-- `Δ[n]` 的泛顶维单纯形。 -/
noncomputable def standardSimplexTopSimplex (n : ℕ) :
    (Δ[n] : SSet.{0}).obj (Opposite.op (SimplexCategory.mk n)) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk n))

/-- 在泛单纯形上，先作细分再施以末顶点映射，所得复合减去恒等映射。 -/
noncomputable def standardBarycentricLastVertexDiscrepancy (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).X n :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain (Δ[n] : SSet.{0}) n
      (standardSimplexTopSimplex n) ≫
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap (Δ[n] : SSet.{0})).f n -
    (Δ[n] : SSet.{0}).ιChainComplex (standardSimplexTopSimplex n)

@[simp]
theorem yonedaEquiv_symm_apply_standardSimplexTopSimplex
    {X : SSet.{0}} (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    (SSet.yonedaEquiv.symm x).app _ (standardSimplexTopSimplex n) = x := by
  change X.map (𝟙 (Opposite.op (SimplexCategory.mk n))) x = x
  simp

/-- 任意单纯形上的差由泛单纯形上的差转移而得。 -/
theorem standardBarycentricLastVertexDiscrepancy_transport
    (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    standardBarycentricLastVertexDiscrepancy n ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
          (AddCommGrpCat.of ℤ)).f n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain X n x ≫
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f n -
        X.ιChainComplex x := by
  rw [standardBarycentricLastVertexDiscrepancy, Preadditive.sub_comp, Category.assoc]
  have hlast := congrArg (fun k ↦ k.f n)
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap_naturality (SSet.yonedaEquiv.symm x))
  change (SSet.chainComplexMap (SSet.sd.map (SSet.yonedaEquiv.symm x))
      (AddCommGrpCat.of ℤ)).f n ≫ (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f n =
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap (Δ[n] : SSet.{0})).f n ≫
      (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
        (AddCommGrpCat.of ℤ)).f n at hlast
  rw [← hlast, ← Category.assoc, ← _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain_naturality,
    SSet.ι_chainComplexMap_f]
  change _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain X n
        ((SSet.yonedaEquiv.symm x).app _ (standardSimplexTopSimplex n)) ≫
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f n -
        X.ιChainComplex
          ((SSet.yonedaEquiv.symm x).app _ (standardSimplexTopSimplex n)) = _
  rw [yonedaEquiv_symm_apply_standardSimplexTopSimplex]

/-- 低维棱柱链所给出的面项。 -/
noncomputable def standardPrismFaceChain
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).X (n + 1))
    (m : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((Δ[m] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).X m :=
  match m with
  | 0 => 0
  | n + 1 =>
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (prism n ≫
          (SSet.chainComplexMap
            (SSet.stdSimplex.map (SimplexCategory.δ i))
            (AddCommGrpCat.of ℤ)).f (n + 1))

/-- 无环模型方法所余的最少数据。其等式为泛单纯形上的棱柱
恒等式，即上述差等于棱柱的边界与所有面上的棱柱经转移后所得各项之和。 -/
structure BarycentricLastVertexPrismData where
  /-- 每个标准单纯形上提高次数的泛棱柱链。 -/
  prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
    ((Δ[n] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).X (n + 1)
  /-- 它的边界等于细分后取末顶点与恒等映射之差，再减去转移后的各面棱柱之和。 -/
  boundary : ∀ n : ℕ,
    standardBarycentricLastVertexDiscrepancy n =
      prism n ≫
          ((Δ[n] : SSet.{0}).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n +
        standardPrismFaceChain prism n

/-- 沿 `x` 所表示的单纯形转移泛棱柱链。 -/
noncomputable def barycentricLastVertexPrismSimplexChain
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    AddCommGrpCat.of ℤ ⟶
      (X.chainComplex (AddCommGrpCat.of ℤ)).X (n + 1) :=
  P.prism n ≫
    (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
      (AddCommGrpCat.of ℤ)).f (n + 1)

/-- `X` 的自由整系数单纯链上提高次数的棱柱算子。 -/
noncomputable def barycentricLastVertexPrismComponent
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      (X.chainComplex (AddCommGrpCat.of ℤ)).X (n + 1) :=
  Sigma.desc (barycentricLastVertexPrismSimplexChain P X n)

@[reassoc (attr := simp)]
theorem iota_barycentricLastVertexPrismComponent
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    X.ιChainComplex x ≫ barycentricLastVertexPrismComponent P X n =
      barycentricLastVertexPrismSimplexChain P X n x := by
  apply Sigma.ι_comp_desc

/-- 转移泛单纯形各面上的棱柱之和，等同于先施以源复形的微分，
再施以低一维的棱柱分量。 -/
theorem standardPrismFaceChain_transport_succ
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    standardPrismFaceChain P.prism (n + 1) ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
          (AddCommGrpCat.of ℤ)).f (n + 1) =
      X.ιChainComplex x ≫
        (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
          barycentricLastVertexPrismComponent P X n := by
  rw [standardPrismFaceChain, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, Category.assoc]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, iota_barycentricLastVertexPrismComponent,
    barycentricLastVertexPrismSimplexChain]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun k ↦ ((-1 : ℤ) ^ i.val) • k)
  let F := (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
  have hδ := SSet.stdSimplex.δ_comp_yonedaEquiv_symm x i
  have hmap := F.congr_map hδ
  rw [Functor.map_comp] at hmap
  have hn := congrArg (fun k ↦ k.f (n + 1)) hmap
  change (SSet.chainComplexMap
        (SSet.stdSimplex.map (SimplexCategory.δ i))
        (AddCommGrpCat.of ℤ)).f (n + 1) ≫
      (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
        (AddCommGrpCat.of ℤ)).f (n + 1) =
    (SSet.chainComplexMap
      (SSet.yonedaEquiv.symm (X.δ i x))
      (AddCommGrpCat.of ℤ)).f (n + 1) at hn
  calc
    _ = P.prism n ≫
        ((SSet.chainComplexMap
            (SSet.stdSimplex.map (SimplexCategory.δ i))
            (AddCommGrpCat.of ℤ)).f (n + 1) ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
            (AddCommGrpCat.of ℤ)).f (n + 1)) := Category.assoc _ _ _
    _ = _ := congrArg (fun k ↦ P.prism n ≫ k) hn

/-- 将泛棱柱方程转移到正维单纯形上。 -/
theorem barycentricLastVertexPrismSimplex_boundary_succ
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain X (n + 1) x ≫
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f (n + 1) -
        X.ιChainComplex x =
      barycentricLastVertexPrismSimplexChain P X (n + 1) x ≫
          (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
        X.ιChainComplex x ≫
          (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
            barycentricLastVertexPrismComponent P X n := by
  rw [← standardBarycentricLastVertexDiscrepancy_transport, P.boundary, Preadditive.add_comp]
  apply congrArg₂ (· + ·)
  · unfold barycentricLastVertexPrismSimplexChain
    rw [Category.assoc, Category.assoc]
    congr 1
    exact ((SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
      (AddCommGrpCat.of ℤ)).comm (n + 2) (n + 1)).symm
  · exact standardPrismFaceChain_transport_succ P X n x

/-- 零次泛棱柱方程不含更低维的面项。 -/
theorem barycentricLastVertexPrismSimplex_boundary_zero
    (P : BarycentricLastVertexPrismData) (X : SSet.{0})
    (x : X.obj (Opposite.op (SimplexCategory.mk 0))) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain X 0 x ≫
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f 0 -
        X.ιChainComplex x =
      barycentricLastVertexPrismSimplexChain P X 0 x ≫
        (X.chainComplex (AddCommGrpCat.of ℤ)).d 1 0 := by
  rw [← standardBarycentricLastVertexDiscrepancy_transport, P.boundary, standardPrismFaceChain,
    add_zero]
  unfold barycentricLastVertexPrismSimplexChain
  rw [Category.assoc, Category.assoc]
  congr 1
  exact ((SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
    (AddCommGrpCat.of ℤ)).comm 1 0).symm

/-- 转移后的棱柱算子在正次数上满足链同伦方程。 -/
theorem barycentricLastVertexPrismComponent_identity_succ
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) (n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical X ≫
          _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f (n + 1) =
      (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
          barycentricLastVertexPrismComponent P X n +
        barycentricLastVertexPrismComponent P X (n + 1) ≫
          (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
        𝟙 ((X.chainComplex (AddCommGrpCat.of ℤ)).X (n + 1)) := by
  apply X.chainComplex_hom_ext
  intro x
  change X.ιChainComplex x ≫
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionComponent X (n + 1) ≫
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f (n + 1)) = _
  rw [← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent]
  simp only [Preadditive.comp_add, Category.comp_id]
  simp only [← Category.assoc, iota_barycentricLastVertexPrismComponent]
  rw [← sub_eq_iff_eq_add]
  simpa only [Category.assoc, add_comm] using
    barycentricLastVertexPrismSimplex_boundary_succ P X n x

/-- 转移后的棱柱算子在零次满足链同伦方程。 -/
theorem barycentricLastVertexPrismComponent_identity_zero
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical X ≫
          _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f 0 =
      barycentricLastVertexPrismComponent P X 0 ≫
          (X.chainComplex (AddCommGrpCat.of ℤ)).d 1 0 +
        𝟙 ((X.chainComplex (AddCommGrpCat.of ℤ)).X 0) := by
  apply X.chainComplex_hom_ext
  intro x
  change X.ιChainComplex x ≫
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionComponent X 0 ≫
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X).f 0) = _
  rw [← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent]
  simp only [Preadditive.comp_add, Category.comp_id]
  simp only [← Category.assoc, iota_barycentricLastVertexPrismComponent]
  rw [← sub_eq_iff_eq_add]
  exact barycentricLastVertexPrismSimplex_boundary_zero P X x

/-- 同伦族，其支撑恰在从 `i` 次到 `i+1` 次的分量上。 -/
noncomputable def barycentricLastVertexPrismHom
    (P : BarycentricLastVertexPrismData) (X : SSet.{0})
    (i j : ℕ) :
    (X.chainComplex (AddCommGrpCat.of ℤ)).X i ⟶
      (X.chainComplex (AddCommGrpCat.of ℤ)).X j :=
  if h : j = i + 1 then by
    subst j
    exact barycentricLastVertexPrismComponent P X i
  else 0

@[simp]
theorem barycentricLastVertexPrismHom_succ
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) (i : ℕ) :
    barycentricLastVertexPrismHom P X i (i + 1) =
      barycentricLastVertexPrismComponent P X i := by
  simp [barycentricLastVertexPrismHom]

/-- 泛单纯形上的一族相容棱柱给出所需的链同伦。 -/
noncomputable def barycentricSubdivisionLastVertexHomotopy
    (P : BarycentricLastVertexPrismData) (X : SSet.{0}) :
    Homotopy
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical X ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X)
      (𝟙 (X.chainComplex (AddCommGrpCat.of ℤ))) where
  hom := barycentricLastVertexPrismHom P X
  zero i j hij := by
    rw [barycentricLastVertexPrismHom]
    split_ifs with h
    · exfalso
      apply hij
      rw [ComplexShape.down_Rel]
      exact h.symm
    · rfl
  comm i := by
    cases i with
    | zero =>
        rw [Homotopy.dNext_zero_chainComplex,
          Homotopy.prevD_chainComplex]
        simp only [barycentricLastVertexPrismHom_succ, zero_add,
          HomologicalComplex.id_f]
        exact barycentricLastVertexPrismComponent_identity_zero P X
    | succ n =>
        rw [Homotopy.dNext_succ_chainComplex,
          Homotopy.prevD_chainComplex]
        simp only [barycentricLastVertexPrismHom_succ,
          HomologicalComplex.id_f]
        exact barycentricLastVertexPrismComponent_identity_succ P X n

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy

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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.BarycentricHomotopy

namespace OAI.AlgebraicTopology.Singular.StandardSimplexCone

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可证。

# 标准单纯形链上的锥收缩

在开头添加第零个顶点，可在每个标准单纯形上定义一个额外的退化映射。对于整系数
单纯链，这就是经典的锥算子。本文件在
`SSet.chainComplex` 采用的余积基上构造该算子，并证明其正次收缩恒等式。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits PartialOrder Simplicial

section
section

/-- 在 `Δ[m]` 的一个单纯形的开头添加第零个顶点。 -/
noncomputable def standardSimplexZeroConeSimplex
    (m n : ℕ)
    (x : (Δ[m] : SSet.{0}).obj (Opposite.op (SimplexCategory.mk n))) :
    (Δ[m] : SSet.{0}).obj (Opposite.op (SimplexCategory.mk (n + 1))) :=
  SSet.stdSimplex.objEquiv.symm
    (SSet.Augmented.StandardSimplex.shift (SSet.stdSimplex.objEquiv x))

/-- 去掉刚添加在开头的第零个顶点，即恢复原单纯形。 -/
@[simp]
theorem standardSimplexZeroConeSimplex_delta_zero
    (m n : ℕ)
    (x : (Δ[m] : SSet.{0}).obj (Opposite.op (SimplexCategory.mk n))) :
    (Δ[m] : SSet.{0}).δ 0 (standardSimplexZeroConeSimplex m n x) = x :=
  ConcreteCategory.congr_hom
    ((SSet.Augmented.StandardSimplex.extraDegeneracy (SimplexCategory.mk m)).s_comp_δ₀ n) x

/-- 锥的每个后续面都是原单纯形中前一编号的面所成的锥。 -/
@[simp]
theorem standardSimplexZeroConeSimplex_delta_succ
    (m n : ℕ) (i : Fin (n + 2))
    (x : (Δ[m] : SSet.{0}).obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    (Δ[m] : SSet.{0}).δ i.succ (standardSimplexZeroConeSimplex m (n + 1) x) =
      standardSimplexZeroConeSimplex m n ((Δ[m] : SSet.{0}).δ i x) :=
  ConcreteCategory.congr_hom
    ((SSet.Augmented.StandardSimplex.extraDegeneracy (SimplexCategory.mk m)).s_comp_δ n i) x

/-- 在 `n` 次的所有基单纯形上定义的整系数锥算子。 -/
noncomputable def standardSimplexZeroConeComponent
    (m n : ℕ) :
    ((Δ[m] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      ((Δ[m] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).X (n + 1) :=
  Sigma.desc (fun x ↦
    (Δ[m] : SSet.{0}).ιChainComplex
      (standardSimplexZeroConeSimplex m n x))

@[reassoc (attr := simp)]
theorem iota_standardSimplexZeroConeComponent
    (m n : ℕ)
    (x : (Δ[m] : SSet.{0}).obj (Opposite.op (SimplexCategory.mk n))) :
    (Δ[m] : SSet.{0}).ιChainComplex x ≫
        standardSimplexZeroConeComponent m n =
      (Δ[m] : SSet.{0}).ιChainComplex
        (standardSimplexZeroConeSimplex m n x) :=
  Sigma.ι_comp_desc _ _

/-- 在每个正次数上，以第零个顶点为锥顶的锥算子收缩标准
单纯形的整系数链。 -/
theorem standardSimplexZeroConeComponent_boundary_succ
    (m n : ℕ) :
    standardSimplexZeroConeComponent m (n + 1) ≫
          ((Δ[m] : SSet.{0}).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
        ((Δ[m] : SSet.{0}).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
          standardSimplexZeroConeComponent m n =
      𝟙 (((Δ[m] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1)) := by
  apply (Δ[m] : SSet.{0}).chainComplex_hom_ext
  intro x
  simp only [Preadditive.comp_add, Category.comp_id]
  rw [← Category.assoc, iota_standardSimplexZeroConeComponent, SSet.ιChainComplex_d,
    ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, iota_standardSimplexZeroConeComponent]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul,
    standardSimplexZeroConeSimplex_delta_zero,
    standardSimplexZeroConeSimplex_delta_succ, Fin.val_succ, pow_succ]
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp

/-- 正次锥算子给出标准单纯形内每个正次循环的填充。 -/
theorem standardSimplexZeroConeComponent_fills_cycle
    (m n : ℕ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((Δ[m] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).X (n + 1))
    (hz : z ≫
      ((Δ[m] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).d (n + 1) n = 0) :
    z ≫ standardSimplexZeroConeComponent m (n + 1) ≫
        ((Δ[m] : SSet.{0}).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = z := by
  have h := congrArg (fun f ↦ z ≫ f)
    (standardSimplexZeroConeComponent_boundary_succ m n)
  simp only [Preadditive.comp_add, Category.comp_id] at h
  simp only [← Category.assoc, hz, zero_comp, add_zero] at h
  exact h

/-- 将细分映射与末顶点映射依次复合，再减去恒等映射，所得的链映射。 -/
noncomputable def barycentricLastVertexDiscrepancyChainMap (X : SSet.{0}) :
    X.chainComplex (AddCommGrpCat.of ℤ) ⟶
      X.chainComplex (AddCommGrpCat.of ℤ) :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical X ≫
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X - 𝟙 _

/-- 泛差链是差链映射在泛顶维单纯形上的
取值。 -/
theorem standardBarycentricLastVertexDiscrepancy_eq_top_comp
    (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy n =
      (Δ[n] : SSet.{0}).ιChainComplex (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex n) ≫
        (barycentricLastVertexDiscrepancyChainMap
          (Δ[n] : SSet.{0})).f n := by
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy,
    barycentricLastVertexDiscrepancyChainMap]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.sub_f_apply,
    HomologicalComplex.id_f, Preadditive.comp_sub, Category.comp_id]
  rw [← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical_f,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent]

/-- 差链映射在一个单纯形上的取值，就是沿该单纯形传递
泛差链所得的链。 -/
theorem iota_barycentricLastVertexDiscrepancyChainMap
    (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    X.ιChainComplex x ≫
        (barycentricLastVertexDiscrepancyChainMap X).f n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy n ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
          (AddCommGrpCat.of ℤ)).f n := by
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy_transport,
    barycentricLastVertexDiscrepancyChainMap]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.sub_f_apply,
    HomologicalComplex.id_f, Preadditive.comp_sub, Category.comp_id]
  rw [← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical_f,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent]

/-- 泛单纯形的一个面表示对应的标准余面映射。 -/
theorem yonedaEquiv_symm_standardSimplexTopSimplex_delta
    (n : ℕ) (i : Fin (n + 2)) :
    SSet.yonedaEquiv.symm
        ((Δ[n + 1] : SSet.{0}).δ i
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex (n + 1))) =
      SSet.stdSimplex.map (SimplexCategory.δ i) := by
  have h := SSet.stdSimplex.δ_comp_yonedaEquiv_symm
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex (n + 1)) i
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex,
    SSet.yonedaEquiv_symm_stdSimplex_id, Category.comp_id] at h
  exact h.symm

/-- 泛差链的边界等于沿所有面传递低一维的泛差链所得各链的
交错和。 -/
theorem standardBarycentricLastVertexDiscrepancy_boundary
    (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 1) ≫
        ((Δ[n + 1] : SSet.{0}).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy n ≫
          (SSet.chainComplexMap
            (SSet.yonedaEquiv.symm
              ((Δ[n + 1] : SSet.{0}).δ i
                (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex (n + 1))))
            (AddCommGrpCat.of ℤ)).f n) := by
  rw [standardBarycentricLastVertexDiscrepancy_eq_top_comp, Category.assoc,
    (barycentricLastVertexDiscrepancyChainMap (Δ[n + 1] : SSet.{0})).comm,
    ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← iota_barycentricLastVertexDiscrepancyChainMap]

/-- 同一个差链边界公式，用递归棱柱方程中出现的
标准余面映射表示。 -/
theorem standardBarycentricLastVertexDiscrepancy_boundary_stdSimplex
    (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 1) ≫
        ((Δ[n + 1] : SSet.{0}).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy n ≫
          (SSet.chainComplexMap
            (SSet.stdSimplex.map (SimplexCategory.δ i))
            (AddCommGrpCat.of ℤ)).f n) := by
  rw [standardBarycentricLastVertexDiscrepancy_boundary]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [yonedaEquiv_symm_standardSimplexTopSimplex_delta]

/-- 零单纯形唯一的极大旗仅由它的单个顶点组成。 -/
theorem permutationMaximalFlagSimplex_one_zero :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex (1 : Equiv.Perm (Fin 1)) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains.subdividedZeroSimplexVertex := by
  refine ComposableArrows.ext (fun k ↦ ?_) (fun k hk ↦ ?_)
  · fin_cases k
    apply NonemptyFiniteChains.ext
    change _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixFinset (1 : Equiv.Perm (Fin 1)) 0 =
      {ULift.up (0 : Fin 1)}
    ext z
    rcases z with ⟨z⟩
    fin_cases z
    simp [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixFinset]
  · apply Subsingleton.elim

/-- 适用于所有次数的典范细分链映射在零次与直接在顶点上
给出的构造一致。 -/
theorem barycentricSubdivisionChainMapCanonical_f_zero
    (X : SSet.{0}) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical X).f 0 =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains.barycentricSubdivisionChainMapZero X := by
  apply X.chainComplex_hom_ext
  intro x
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical_f,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains.iota_barycentricSubdivisionChainMapZero]
  simp [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains.barycentricSubdivisionVertex, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger,
    permutationMaximalFlagSimplex_one_zero, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains.subdividedStandardZeroVertex]

/-- 泛差链在零次为零。 -/
@[simp]
theorem standardBarycentricLastVertexDiscrepancy_zero :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy 0 = 0 := by
  rw [standardBarycentricLastVertexDiscrepancy_eq_top_comp,
    barycentricLastVertexDiscrepancyChainMap]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.sub_f_apply,
    HomologicalComplex.id_f]
  rw [barycentricSubdivisionChainMapCanonical_f_zero,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains.barycentricSubdivisionChainMapZero_comp_lastVertex]
  simp

/-- 沿任意单纯集的每个单纯形传递同一条升次的
泛链。 -/
noncomputable def universalStandardSimplexPrismComponent
    (n : ℕ)
    (p : AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1))
    (X : SSet.{0}) :
    (X.chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      (X.chainComplex (AddCommGrpCat.of ℤ)).X (n + 1) :=
  Sigma.desc (fun x ↦ p ≫
    (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
      (AddCommGrpCat.of ℤ)).f (n + 1))

@[reassoc (attr := simp)]
theorem iota_universalStandardSimplexPrismComponent
    (n : ℕ)
    (p : AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1))
    (X : SSet.{0})
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    X.ιChainComplex x ≫ universalStandardSimplexPrismComponent n p X =
      p ≫ (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
        (AddCommGrpCat.of ℤ)).f (n + 1) := by
  apply Sigma.ι_comp_desc

/-- 各面上的棱柱之和可通过先取泛顶维单纯形的边界，再应用传递后的
低一维棱柱算子得到。 -/
theorem standardPrismFaceChain_eq_top_boundary_comp
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1))
    (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain prism (n + 1) =
      (Δ[n + 1] : SSet.{0}).ιChainComplex
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex (n + 1)) ≫
        ((Δ[n + 1] : SSet.{0}).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        universalStandardSimplexPrismComponent n (prism n)
          (Δ[n + 1] : SSet.{0}) := by
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain, ← Category.assoc,
    SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,
    iota_universalStandardSimplexPrismComponent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [yonedaEquiv_symm_standardSimplexTopSimplex_delta]

/-- 传递各面上的原始棱柱之和，等同于先取源复形的边界，再应用传递后的原始
棱柱算子。 -/
theorem standardPrismFaceChain_transport_raw
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1))
    (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain prism (n + 1) ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
          (AddCommGrpCat.of ℤ)).f (n + 1) =
      X.ιChainComplex x ≫
        (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        universalStandardSimplexPrismComponent n (prism n) X := by
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, Category.assoc]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,
    iota_universalStandardSimplexPrismComponent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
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
    _ = prism n ≫
        ((SSet.chainComplexMap
            (SSet.stdSimplex.map (SimplexCategory.δ i))
            (AddCommGrpCat.of ℤ)).f (n + 1) ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
            (AddCommGrpCat.of ℤ)).f (n + 1)) := Category.assoc _ _ _
    _ = _ := congrArg (fun k ↦ prism n ≫ k) hn

/-- 一个泛棱柱方程在每个单纯集的相应次数上
诱导对应的算子方程。 -/
theorem universalStandardSimplexPrismComponent_boundary_succ
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1))
    (n : ℕ)
    (h : _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 1) =
      prism (n + 1) ≫
          ((Δ[n + 1] : SSet.{0}).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain prism (n + 1))
    (X : SSet.{0}) :
    (barycentricLastVertexDiscrepancyChainMap X).f (n + 1) =
      universalStandardSimplexPrismComponent (n + 1)
          (prism (n + 1)) X ≫
        (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
      (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        universalStandardSimplexPrismComponent n (prism n) X := by
  apply X.chainComplex_hom_ext
  intro x
  simp only [Preadditive.comp_add]
  rw [iota_barycentricLastVertexDiscrepancyChainMap, h,
    Preadditive.add_comp]
  apply congrArg₂ (fun a b ↦ a + b)
  · rw [← Category.assoc, iota_universalStandardSimplexPrismComponent]
    simp only [Category.assoc]
    congr 1
    exact ((SSet.chainComplexMap (SSet.yonedaEquiv.symm x)
      (AddCommGrpCat.of ℤ)).comm (n + 2) (n + 1)).symm
  · exact standardPrismFaceChain_transport_raw prism X n x

/-- 一旦已知 `n+1` 次的棱柱方程，定义下一个棱柱所用的余项
就是循环。相消正是恒等式 `∂² = 0` 的结果，这里通过传递后的
泛棱柱算子来表达这一恒等式。 -/
theorem standardBarycentricLastVertexPrismResidual_cycle_succ
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1))
    (n : ℕ)
    (h : _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 1) =
      prism (n + 1) ≫
          ((Δ[n + 1] : SSet.{0}).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain prism (n + 1)) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 2) -
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain prism (n + 2)) ≫
      ((Δ[n + 2] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = 0 := by
  let X : SSet.{0} := (Δ[n + 2] : SSet.{0})
  let K := barycentricLastVertexDiscrepancyChainMap X
  let U := universalStandardSimplexPrismComponent (n + 1)
    (prism (n + 1)) X
  let V := universalStandardSimplexPrismComponent n (prism n) X
  have hop := universalStandardSimplexPrismComponent_boundary_succ
    prism n h X
  have hU : U ≫
      (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) =
      K.f (n + 1) -
        (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫ V := by
    dsimp [K, U, V] at hop ⊢
    rw [hop]
    abel
  rw [Preadditive.sub_comp]
  have hface : _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain prism (n + 2) ≫
      (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 2) ≫
        (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) := by
    rw [standardPrismFaceChain_eq_top_boundary_comp]
    change ((X.ιChainComplex (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex (n + 2)) ≫
        (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1)) ≫ U) ≫
          (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = _
    rw [Category.assoc, hU, Preadditive.comp_sub]
    have hdd :
        (X.ιChainComplex (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex (n + 2)) ≫
          (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1)) ≫
            (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n = 0 := by
      rw [Category.assoc,
        (X.chainComplex (AddCommGrpCat.of ℤ)).d_comp_d, comp_zero]
    have hddV :
        (X.ιChainComplex (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardSimplexTopSimplex (n + 2)) ≫
          (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1)) ≫
            (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫ V = 0 := by
      rw [← Category.assoc, hdd, zero_comp]
    rw [hddV, sub_zero, Category.assoc, ← K.comm,
      standardBarycentricLastVertexDiscrepancy_eq_top_comp]
    dsimp [X, K]
    exact (Category.assoc _ _ _).symm
  rw [hface, sub_self]

/-- 用以第零个顶点为锥顶的锥逐一填充各余项，递归得到
泛棱柱链。 -/
noncomputable def canonicalBarycentricLastVertexPrism
    (n : ℕ) : AddCommGrpCat.of ℤ ⟶
      ((Δ[n] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1) :=
  Nat.rec
    0
    (fun n previous =>
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 1) -
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          (previous ≫
            (SSet.chainComplexMap
              (SSet.stdSimplex.map (SimplexCategory.δ i))
              (AddCommGrpCat.of ℤ)).f (n + 1))) ≫
        standardSimplexZeroConeComponent (n + 1) (n + 1)) n

@[simp]
theorem canonicalBarycentricLastVertexPrism_zero :
    _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism 0 = 0 := by
  simp [_root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism]

/-- 递归定义的棱柱是对差链减去各面上的棱柱之和
所得的链取锥。 -/
theorem canonicalBarycentricLastVertexPrism_succ
    (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism (n + 1) =
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 1) -
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism (n + 1)) ≫
        standardSimplexZeroConeComponent (n + 1) (n + 1) := by
  simp [_root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain]

/-- 递归中的第一个余项是循环，因为相应的零次差链与前一个
棱柱都为零。 -/
theorem canonicalBarycentricLastVertexPrismResidual_cycle_one :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy 1 -
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism 1) ≫
      ((Δ[1] : SSet.{0}).chainComplex
        (AddCommGrpCat.of ℤ)).d 1 0 = 0 := by
  rw [Preadditive.sub_comp,
    standardBarycentricLastVertexDiscrepancy_boundary_stdSimplex]
  simp [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain]

/-- 递归取锥所得的泛链在每个次数上都满足完整的
泛棱柱方程。 -/
theorem canonicalBarycentricLastVertexPrism_boundary
    (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy n =
      _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism n ≫
          ((Δ[n] : SSet.{0}).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n +
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism n := by
  induction n with
  | zero =>
      simp [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain]
  | succ n ih =>
      have hcycle :
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 1) -
              _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism (n + 1)) ≫
            ((Δ[n + 1] : SSet.{0}).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 1) n = 0 := by
        cases n with
        | zero =>
            exact canonicalBarycentricLastVertexPrismResidual_cycle_one
        | succ k =>
            exact standardBarycentricLastVertexPrismResidual_cycle_succ
              _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism k ih
      have hfill := standardSimplexZeroConeComponent_fills_cycle
        (n + 1) n
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardBarycentricLastVertexDiscrepancy (n + 1) -
          _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.standardPrismFaceChain _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism (n + 1))
        hcycle
      rw [canonicalBarycentricLastVertexPrism_succ, Category.assoc, hfill]
      abel

/-- 从细分映射与末顶点映射依次复合所得映射到恒等映射的显式典范链同伦，
由递归取锥所得的泛棱柱构造。 -/
noncomputable def barycentricSubdivisionLastVertexHomotopyCanonical
    (X : SSet.{0}) :
    Homotopy
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical X ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap X)
      (𝟙 (X.chainComplex (AddCommGrpCat.of ℤ))) :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricHomotopy.barycentricSubdivisionLastVertexHomotopy
    { prism := _root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.canonicalBarycentricLastVertexPrism
      boundary := canonicalBarycentricLastVertexPrism_boundary } X

end
end

end
end

end OAI.AlgebraicTopology.Singular.StandardSimplexCone

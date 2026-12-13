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
import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Logic.Equiv.PartialEquiv

namespace OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism

open _root_.AlgebraicTopology

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可证。

# 仿射奇异细分的泛棱柱

每个拓扑标准单纯形的奇异链复形在正次都正合。
由此可为细分产生的泛差链提供填充，进而借助无环模型法得到
仿射重心细分与恒等映射之间的棱柱。本文件的第一部分
证明正合性，并为每个正次循环选定一个填充。
-/

section

noncomputable section

open _root_.AlgebraicTopology _root_.CategoryTheory _root_.CategoryTheory.Limits ContinuousMap Set

section
section

/-- 以 `ℤ` 为系数的整系数奇异同调。 -/
abbrev IntegralSingularHomology (k : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  (singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ) |>.obj (TopCat.of X)

/-- 整系数奇异同调在同伦等价下保持不变。 -/
noncomputable def integralSingularHomologyEquivOfHomotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ) (e : X ≃ₕ Y) :
    IntegralSingularHomology k X ≃+ IntegralSingularHomology k Y :=
  let F := (singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  let i : F.obj (TopCat.of X) ≅ F.obj (TopCat.of Y) :=
    CategoryTheory.Iso.mk (F.map f) (F.map g) (by
      rw [← F.map_comp, ← F.map_id]
      exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        e.left_inv.some (AddCommGrpCat.of ℤ) k) (by
      rw [← F.map_comp, ← F.map_id]
      exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        e.right_inv.some (AddCommGrpCat.of ℤ) k)
  i.addCommGroupIsoToAddEquiv

/-- 实拓扑标准单纯形非空且为凸集，因而可缩。 -/
theorem standardTopologicalSimplex_contractibleSpace (m : ℕ) :
    ContractibleSpace (Convexity.StdSimplex ℝ (Fin (m + 1))) :=
  inferInstance

/-- 拓扑标准单纯形的正次整系数奇异同调消失。 -/
theorem standardTopologicalSimplex_integralSingularHomology_isZero
    (m k : ℕ) (hk : k ≠ 0) :
    IsZero (((TopCat.toSSet.obj
      (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
        (AddCommGrpCat.of ℤ)).homology k) := by
  change IsZero (((singularHomologyFunctor AddCommGrpCat k).obj
    (AddCommGrpCat.of ℤ)).obj
      (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1)))))
  let : ContractibleSpace (Convexity.StdSimplex ℝ (Fin (m + 1))) :=
    standardTopologicalSimplex_contractibleSpace m
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit
    (Convexity.StdSimplex ℝ (Fin (m + 1)))
  have hunit :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      AddCommGrpCat k (AddCommGrpCat.of ℤ) (TopCat.of Unit) hk
  let : Subsingleton (IntegralSingularHomology k Unit) :=
    AddCommGrpCat.subsingleton_of_isZero hunit
  let he := integralSingularHomologyEquivOfHomotopyEquiv k e
  let : Subsingleton
      (IntegralSingularHomology k (Convexity.StdSimplex ℝ (Fin (m + 1)))) :=
    ⟨fun x y ↦ he.injective (Subsingleton.elim _ _)⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- 标准单纯形的奇异链复形在每个正次数上都正合。 -/
theorem standardTopologicalSimplex_singularChainExactAt
    (m k : ℕ) (hk : k ≠ 0) :
    ((TopCat.toSSet.obj
      (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
        (AddCommGrpCat.of ℤ)).ExactAt k := by
  let K := (TopCat.toSSet.obj
    (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
      (AddCommGrpCat.of ℤ)
  rw [K.exactAt_iff_isZero_homology]
  exact standardTopologicalSimplex_integralSingularHomology_isZero m k hk

/-- 拓扑标准单纯形中的每个正次循环都是边界。该命题采用
以 `ℤ` 为源的态射来表述，与各细分文件所用的链的表示方式一致。 -/
theorem exists_standardTopologicalSimplex_cycleFiller
    (m n : ℕ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (hz : z ≫
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n = 0) :
    ∃ p : AddCommGrpCat.of ℤ ⟶
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
            (AddCommGrpCat.of ℤ)).X (n + 2),
      p ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = z := by
  let K := (TopCat.toSSet.obj
    (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
      (AddCommGrpCat.of ℤ)
  have hexact : (K.sc' (n + 2) (n + 1) n).Exact :=
    (K.exactAt_iff' (i := n + 2) (j := n + 1) (k := n)
      (by simp) (by simp)).mp
        (standardTopologicalSimplex_singularChainExactAt m (n + 1)
          (by lia))
  have hz1 : K.d (n + 1) n (z 1) = 0 := by
    simpa using CategoryTheory.congr_fun hz 1
  obtain ⟨p, hp⟩ := (ShortComplex.ab_exact_iff _).mp hexact (z 1) hz1
  change K.X (n + 2) at p
  change K.d (n + 2) (n + 1) p = z 1 at hp
  refine ⟨AddCommGrpCat.asHom p, ?_⟩
  apply AddCommGrpCat.int_hom_ext
  change K.d (n + 2) (n + 1) ((AddCommGrpCat.asHom p) 1) = z 1
  rw [AddCommGrpCat.asHom_hom_apply, one_zsmul]
  exact hp

/-- 拓扑标准单纯形中一个正次循环的选定填充。 -/
noncomputable def standardTopologicalSimplexCycleFiller
    (m n : ℕ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (hz : z ≫
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n = 0) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 2) :=
  (exists_standardTopologicalSimplex_cycleFiller m n z hz).choose

/-- 选定的填充具有指定的边界。 -/
theorem standardTopologicalSimplexCycleFiller_boundary
    (m n : ℕ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (hz : z ≫
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n = 0) :
    standardTopologicalSimplexCycleFiller m n z hz ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = z :=
  (exists_standardTopologicalSimplex_cycleFiller m n z hz).choose_spec

/-- 在所有输入上都有定义的正次填充。若输入
是循环，就取选定的填充，否则取零。这样，即使尚未证明循环条件，
也可在结构递归定义中使用这一构造。 -/
noncomputable def standardTopologicalSimplexTotalCycleFiller
    (m n : ℕ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1)) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 2) := by
  classical
  exact if hz : z ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n = 0 then
      standardTopologicalSimplexCycleFiller m n z hz
    else 0

/-- 只要输入是循环，这个处处有定义的填充就具有指定的边界。 -/
theorem standardTopologicalSimplexTotalCycleFiller_boundary
    (m n : ℕ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (hz : z ≫
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n = 0) :
    standardTopologicalSimplexTotalCycleFiller m n z ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = z := by
  rw [standardTopologicalSimplexTotalCycleFiller, dite_eq_left hz]
  exact standardTopologicalSimplexCycleFiller_boundary m n z hz

/-- 将拓扑标准单纯形的恒等映射视为其泛奇异
单纯形。 -/
noncomputable def standardTopologicalSimplexIdentitySimplex (n : ℕ) :
    (TopCat.toSSet.obj
      (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).obj
        (Opposite.op (SimplexCategory.mk n)) :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.id _)

/-- 将泛恒等单纯形沿一个奇异单纯形所表示的映射推前，
即可恢复该奇异单纯形。 -/
@[simp]
theorem standardTopologicalSimplexIdentitySimplex_map
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x)).app _
        (standardTopologicalSimplexIdentitySimplex n) = x := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext w
  rfl

/-- 仿射奇异细分减去恒等映射所得的自然链自同态。 -/
noncomputable def affineSingularSubdivisionDiscrepancyChainMap
    (X : TopCat.{0}) :
    (TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ) ⟶
      (TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ) :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X - 𝟙 _

/-- 拓扑标准 `n` 单纯形上的 `n` 次仿射细分
泛差链。 -/
noncomputable def standardAffineSubdivisionDiscrepancy (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X n :=
  (TopCat.toSSet.obj
      (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).ιChainComplex
        (standardTopologicalSimplexIdentitySimplex n) ≫
    (affineSingularSubdivisionDiscrepancyChainMap
      (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).f n

/-- 在一个奇异单纯形上对差链映射求值，等同于沿该单纯形表示的
连续映射传递泛差链。 -/
theorem iota_affineSingularSubdivisionDiscrepancyChainMap
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex x ≫
        (affineSingularSubdivisionDiscrepancyChainMap X).f n =
      standardAffineSubdivisionDiscrepancy n ≫
        (SSet.chainComplexMap
          (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x))
          (AddCommGrpCat.of ℤ)).f n := by
  unfold standardAffineSubdivisionDiscrepancy
  change (TopCat.toSSet.obj X).ιChainComplex x ≫
        ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X).f n - 𝟙 _) =
      ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).ιChainComplex
            (standardTopologicalSimplexIdentitySimplex n) ≫
          ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap
            (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).f n - 𝟙 _)) ≫
        (SSet.chainComplexMap
          (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x))
          (AddCommGrpCat.of ℤ)).f n
  simp only [Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp]
  let F := SSet.chainComplexMap
    (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x))
    (AddCommGrpCat.of ℤ)
  have htop :
      (TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).ιChainComplex
            (standardTopologicalSimplexIdentitySimplex n) ≫ F.f n =
        (TopCat.toSSet.obj X).ιChainComplex x := by
    dsimp [F]
    rw [SSet.ι_chainComplexMap_f,
      standardTopologicalSimplexIdentitySimplex_map]
  have hnat := congrArg (fun K ↦ K.f n)
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap_naturality
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x))
  change F.f n ≫ (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X).f n =
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap
      (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).f n ≫ F.f n at hnat
  have hA :
      (TopCat.toSSet.obj X).ιChainComplex x ≫
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X).f n =
        ((TopCat.toSSet.obj
            (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).ιChainComplex
              (standardTopologicalSimplexIdentitySimplex n) ≫
            (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap
              (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).f n) ≫ F.f n := by
    rw [← htop, Category.assoc, hnat, ← Category.assoc]
  change _ = _ - _
  rw [hA, htop]

/-- 仿射细分保持每个奇异零单纯形不变。 -/
theorem affineSubdivisionSingularSimplexChain_zero
    (X : TopCat.{0})
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk 0))) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain X 0 x =
      (TopCat.toSSet.obj X).ιChainComplex x := by
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdividedSimplexFundamentalChain,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain]
  classical
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ
    simp [Subsingleton.elim σ 1]
  rw [hperm, Finset.sum_singleton]
  simp only [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger, Equiv.Perm.sign_one, Units.val_one,
    one_zsmul, _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineFlagChainMap_f]
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.iota_affineFlagChainComponent, SSet.ι_chainComplexMap_f]
  congr 1
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext w
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.toSSetObjEquiv_map_apply]
  change X.toSSetObjEquiv _ x
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineFlagContinuousMap 0 0 (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex 1) w) =
    X.toSSetObjEquiv _ x w
  rw [Subsingleton.elim
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineFlagContinuousMap 0 0 (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex 1) w) w]

/-- 仿射细分的泛差链在零次为零。 -/
@[simp]
theorem standardAffineSubdivisionDiscrepancy_zero :
    standardAffineSubdivisionDiscrepancy 0 = 0 := by
  rw [standardAffineSubdivisionDiscrepancy,
    affineSingularSubdivisionDiscrepancyChainMap]
  simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    Preadditive.comp_sub, Category.comp_id]
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap_f,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.iota_affineSingularSubdivisionComponent,
    affineSubdivisionSingularSimplexChain_zero]
  exact sub_self _

/-- 泛恒等单纯形的一个面所表示的映射就是标准仿射
余面包含映射。 -/
theorem singularSimplexTopCatMap_identity_delta
    (n : ℕ) (p : Fin (n + 2)) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2)))) n
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).δ p
            (standardTopologicalSimplexIdentitySimplex (n + 1))) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.standardSimplexFaceTopCatMap n p := by
  ext w
  rfl

/-- 泛差链的边界等于沿所有仿射余面包含映射传递低一维
泛差链所得各链的交错和。 -/
theorem standardAffineSubdivisionDiscrepancy_boundary
    (n : ℕ) :
    standardAffineSubdivisionDiscrepancy (n + 1) ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n =
      ∑ p : Fin (n + 2), (-1 : ℤ) ^ p.val •
        (standardAffineSubdivisionDiscrepancy n ≫
          (SSet.chainComplexMap
            (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.standardSimplexFaceTopCatMap n p))
            (AddCommGrpCat.of ℤ)).f n) := by
  rw [standardAffineSubdivisionDiscrepancy, Category.assoc]
  rw [(affineSingularSubdivisionDiscrepancyChainMap
    (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).comm]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (fun k ↦ ((-1 : ℤ) ^ p.val) • k)
  rw [iota_affineSingularSubdivisionDiscrepancyChainMap,
    singularSimplexTopCatMap_identity_delta]

/-- 沿任意拓扑空间的每个奇异单纯形传递同一条升次的
泛奇异链。 -/
noncomputable def universalAffinePrismComponent
    (n : ℕ)
    (p : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (X : TopCat.{0}) :
    ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X (n + 1) :=
  Sigma.desc (fun x ↦ p ≫
    (SSet.chainComplexMap
      (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x))
      (AddCommGrpCat.of ℤ)).f (n + 1))

@[reassoc (attr := simp)]
theorem iota_universalAffinePrismComponent
    (n : ℕ)
    (p : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (X : TopCat.{0})
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex x ≫
        universalAffinePrismComponent n p X =
      p ≫ (SSet.chainComplexMap
        (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x))
        (AddCommGrpCat.of ℤ)).f (n + 1) := by
  apply Sigma.ι_comp_desc

/-- 标准单纯形各面上的棱柱的原始和。 -/
noncomputable def standardAffinePrismFaceChain
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1)) :
    ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X n :=
  fun n => Nat.casesOn n 0 (fun n =>
      ∑ p : Fin (n + 2), (-1 : ℤ) ^ p.val •
        (prism n ≫
          (SSet.chainComplexMap
            (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.standardSimplexFaceTopCatMap n p))
            (AddCommGrpCat.of ℤ)).f (n + 1)))

@[simp]
theorem standardAffinePrismFaceChain_zero
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1)) :
    standardAffinePrismFaceChain prism 0 = 0 :=
  rfl

/-- 各面上的棱柱之和可通过先取泛恒等单纯形的边界，再应用
传递后的低一维棱柱算子得到。 -/
theorem standardAffinePrismFaceChain_eq_identity_boundary_comp
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (n : ℕ) :
    standardAffinePrismFaceChain prism (n + 1) =
      (TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).ιChainComplex
          (standardTopologicalSimplexIdentitySimplex (n + 1)) ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        universalAffinePrismComponent n (prism n)
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2)))) := by
  rw [standardAffinePrismFaceChain, ← Category.assoc,
    SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,
    iota_universalAffinePrismComponent]
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (fun k ↦ ((-1 : ℤ) ^ p.val) • k)
  rw [singularSimplexTopCatMap_identity_delta]

/-- 沿奇异单纯形传递各面上的原始棱柱之和，等同于先取其源复形中的边界，
再应用传递后的低一维棱柱算子。 -/
theorem standardAffinePrismFaceChain_transport_raw
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk (n + 1)))) :
    standardAffinePrismFaceChain prism (n + 1) ≫
        (SSet.chainComplexMap
          (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X (n + 1) x))
          (AddCommGrpCat.of ℤ)).f (n + 1) =
      (TopCat.toSSet.obj X).ιChainComplex x ≫
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        universalAffinePrismComponent n (prism n) X := by
  rw [standardAffinePrismFaceChain, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, Category.assoc]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,
    iota_universalAffinePrismComponent]
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (fun k ↦ ((-1 : ℤ) ^ p.val) • k)
  let G := (SSet.chainComplexFunctor AddCommGrpCat).obj
    (AddCommGrpCat.of ℤ)
  have hsset :
      TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.standardSimplexFaceTopCatMap n p) ≫
          TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X (n + 1) x) =
        TopCat.toSSet.map
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n ((TopCat.toSSet.obj X).δ p x)) := by
    rw [← Functor.map_comp, _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap_delta]
  have hmap := G.congr_map hsset
  rw [Functor.map_comp] at hmap
  have hn := congrArg (fun K ↦ K.f (n + 1)) hmap
  change (SSet.chainComplexMap
        (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.standardSimplexFaceTopCatMap n p))
        (AddCommGrpCat.of ℤ)).f (n + 1) ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X (n + 1) x))
        (AddCommGrpCat.of ℤ)).f (n + 1) =
    (SSet.chainComplexMap
      (TopCat.toSSet.map
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n ((TopCat.toSSet.obj X).δ p x)))
      (AddCommGrpCat.of ℤ)).f (n + 1) at hn
  rw [hn]

/-- 一个泛棱柱方程在每个拓扑空间的相应次数上
诱导对应的算子方程。 -/
theorem universalAffinePrismComponent_boundary_succ
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (n : ℕ)
    (h : standardAffineSubdivisionDiscrepancy (n + 1) =
      prism (n + 1) ≫
          ((TopCat.toSSet.obj
            (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
        standardAffinePrismFaceChain prism (n + 1))
    (X : TopCat.{0}) :
    (affineSingularSubdivisionDiscrepancyChainMap X).f (n + 1) =
      universalAffinePrismComponent (n + 1) (prism (n + 1)) X ≫
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
      ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        universalAffinePrismComponent n (prism n) X := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro x
  simp only [Preadditive.comp_add]
  rw [iota_affineSingularSubdivisionDiscrepancyChainMap, h,
    Preadditive.add_comp]
  apply congrArg₂ (fun a b ↦ a + b)
  · rw [← Category.assoc, iota_universalAffinePrismComponent]
    simp only [Category.assoc]
    congr 1
    symm
    exact (SSet.chainComplexMap
      (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X (n + 1) x))
      (AddCommGrpCat.of ℤ)).comm (n + 2) (n + 1)
  · exact standardAffinePrismFaceChain_transport_raw prism X n x

/-- 一旦已知 `n+1` 次的棱柱方程，定义下一个棱柱所用的余项
就是循环。相消来自链恒等式 `∂² = 0`。 -/
theorem standardAffinePrismResidual_cycle_succ
    (prism : ∀ n : ℕ, AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (n : ℕ)
    (h : standardAffineSubdivisionDiscrepancy (n + 1) =
      prism (n + 1) ≫
          ((TopCat.toSSet.obj
            (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
        standardAffinePrismFaceChain prism (n + 1)) :
    (standardAffineSubdivisionDiscrepancy (n + 2) -
        standardAffinePrismFaceChain prism (n + 2)) ≫
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 3))))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = 0 := by
  let X : TopCat := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 3)))
  let K := affineSingularSubdivisionDiscrepancyChainMap X
  let U := universalAffinePrismComponent (n + 1) (prism (n + 1)) X
  let V := universalAffinePrismComponent n (prism n) X
  have hop := universalAffinePrismComponent_boundary_succ prism n h X
  have hU : U ≫
      ((TopCat.toSSet.obj X).chainComplex
        (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) =
      K.f (n + 1) -
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n ≫ V := by
    dsimp [K, U, V] at hop ⊢
    rw [hop]
    abel
  rw [Preadditive.sub_comp]
  have hface : standardAffinePrismFaceChain prism (n + 2) ≫
      ((TopCat.toSSet.obj X).chainComplex
        (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) =
      standardAffineSubdivisionDiscrepancy (n + 2) ≫
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) := by
    rw [standardAffinePrismFaceChain_eq_identity_boundary_comp]
    change (((TopCat.toSSet.obj X).ιChainComplex
          (standardTopologicalSimplexIdentitySimplex (n + 2)) ≫
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1)) ≫ U) ≫
          ((TopCat.toSSet.obj X).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = _
    rw [Category.assoc, hU, Preadditive.comp_sub]
    have hdd :
        ((TopCat.toSSet.obj X).ιChainComplex
            (standardTopologicalSimplexIdentitySimplex (n + 2)) ≫
          ((TopCat.toSSet.obj X).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1)) ≫
            ((TopCat.toSSet.obj X).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 1) n = 0 := by
      rw [Category.assoc,
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d_comp_d, comp_zero]
    have hddV :
        ((TopCat.toSSet.obj X).ιChainComplex
            (standardTopologicalSimplexIdentitySimplex (n + 2)) ≫
          ((TopCat.toSSet.obj X).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1)) ≫
            ((TopCat.toSSet.obj X).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 1) n ≫ V = 0 := by
      rw [← Category.assoc, hdd, zero_comp]
    rw [hddV, sub_zero]
    rw [Category.assoc, ← K.comm]
    unfold standardAffineSubdivisionDiscrepancy
    dsimp [X, K]
    exact (Category.assoc _ _ _).symm
  rw [hface, sub_self]

/-- 递归定义的泛仿射棱柱，通过填充扣除各面上的棱柱后
剩余的差链得到。 -/
noncomputable def canonicalAffineSubdivisionPrism
    (n : ℕ) : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1) :=
  Nat.rec
    0
    (fun n previous =>
      standardTopologicalSimplexTotalCycleFiller (n + 1) n
        (standardAffineSubdivisionDiscrepancy (n + 1) -
          ∑ p : Fin (n + 2), (-1 : ℤ) ^ p.val •
            (previous ≫
              (SSet.chainComplexMap
                (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.standardSimplexFaceTopCatMap n p))
                (AddCommGrpCat.of ℤ)).f (n + 1)))) n

@[simp]
theorem canonicalAffineSubdivisionPrism_zero :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism 0 = 0 := by
  simp [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism]

/-- 后继棱柱是差链减去各面上的棱柱之和所得余项的选定填充。 -/
theorem canonicalAffineSubdivisionPrism_succ (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism (n + 1) =
      standardTopologicalSimplexTotalCycleFiller (n + 1) n
        (standardAffineSubdivisionDiscrepancy (n + 1) -
          standardAffinePrismFaceChain _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism (n + 1)) := by
  simp [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism, standardAffinePrismFaceChain]

/-- 递归中的第一个余项是循环，因为相应的零次差链和前一个棱柱
都为零。 -/
theorem canonicalAffineSubdivisionPrismResidual_cycle_one :
    (standardAffineSubdivisionDiscrepancy 1 -
        standardAffinePrismFaceChain _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism 1) ≫
      ((TopCat.toSSet.obj
        (TopCat.of (Convexity.StdSimplex ℝ (Fin 2)))).chainComplex
          (AddCommGrpCat.of ℤ)).d 1 0 = 0 := by
  rw [Preadditive.sub_comp,
    standardAffineSubdivisionDiscrepancy_boundary]
  simp [standardAffinePrismFaceChain]

/-- 递归填充所得的泛链在每个次数上都满足完整的
棱柱方程。 -/
theorem canonicalAffineSubdivisionPrism_boundary (n : ℕ) :
    standardAffineSubdivisionDiscrepancy n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism n ≫
          ((TopCat.toSSet.obj
            (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 1) n +
        standardAffinePrismFaceChain _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hcycle :
          (standardAffineSubdivisionDiscrepancy (n + 1) -
              standardAffinePrismFaceChain _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism (n + 1)) ≫
            ((TopCat.toSSet.obj
              (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
                (AddCommGrpCat.of ℤ)).d (n + 1) n = 0 := by
        cases n with
        | zero =>
            exact canonicalAffineSubdivisionPrismResidual_cycle_one
        | succ k =>
            exact standardAffinePrismResidual_cycle_succ
              _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism k ih
      have hfill := standardTopologicalSimplexTotalCycleFiller_boundary
        (n + 1) n
        (standardAffineSubdivisionDiscrepancy (n + 1) -
          standardAffinePrismFaceChain _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism (n + 1))
        hcycle
      rw [canonicalAffineSubdivisionPrism_succ, hfill]
      abel

/-- 将典范泛棱柱传递到每个 `n` 次奇异单纯形上。 -/
noncomputable def affineSingularSubdivisionPrismComponent
    (X : TopCat.{0}) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X (n + 1) :=
  universalAffinePrismComponent n (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism n) X

@[reassoc (attr := simp)]
theorem iota_affineSingularSubdivisionPrismComponent
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex x ≫
        affineSingularSubdivisionPrismComponent X n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism n ≫
        (SSet.chainComplexMap
          (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x))
          (AddCommGrpCat.of ℤ)).f (n + 1) :=
  iota_universalAffinePrismComponent n (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism n) X x

/-- 典范仿射棱柱的各分量关于连续映射具有自然性。 -/
theorem affineSingularSubdivisionPrismComponent_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f)
        (AddCommGrpCat.of ℤ)).f n ≫
      affineSingularSubdivisionPrismComponent Y n =
    affineSingularSubdivisionPrismComponent X n ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f)
        (AddCommGrpCat.of ℤ)).f (n + 1) := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro x
  rw [← Category.assoc, SSet.ι_chainComplexMap_f,
    iota_affineSingularSubdivisionPrismComponent, ← Category.assoc,
    iota_affineSingularSubdivisionPrismComponent]
  let G := (SSet.chainComplexFunctor AddCommGrpCat).obj
    (AddCommGrpCat.of ℤ)
  have hsset :
      TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x) ≫
          TopCat.toSSet.map f =
        TopCat.toSSet.map
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap Y n ((TopCat.toSSet.map f).app _ x)) := by
    rw [← Functor.map_comp, ← _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap_map]
  have hmap := G.congr_map hsset
  rw [Functor.map_comp] at hmap
  have hn := congrArg (fun K ↦ K.f (n + 1)) hmap
  change (SSet.chainComplexMap
      (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n x))
      (AddCommGrpCat.of ℤ)).f (n + 1) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f)
        (AddCommGrpCat.of ℤ)).f (n + 1) =
    (SSet.chainComplexMap
      (TopCat.toSSet.map
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap Y n ((TopCat.toSSet.map f).app _ x)))
      (AddCommGrpCat.of ℤ)).f (n + 1) at hn
  rw [Category.assoc, hn]

/-- 在正次数上，传递后的典范棱柱满足差链方程。 -/
theorem affineSingularSubdivisionPrismComponent_discrepancy_succ
    (X : TopCat.{0}) (n : ℕ) :
    (affineSingularSubdivisionDiscrepancyChainMap X).f (n + 1) =
      affineSingularSubdivisionPrismComponent X (n + 1) ≫
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
      ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        affineSingularSubdivisionPrismComponent X n := by
  simpa only [affineSingularSubdivisionPrismComponent] using
    universalAffinePrismComponent_boundary_succ
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.canonicalAffineSubdivisionPrism n
        (canonicalAffineSubdivisionPrism_boundary (n + 1)) X

/-- 在零次，传递后的典范棱柱满足差链方程，其中
没有低一维的面所对应的项。 -/
theorem affineSingularSubdivisionPrismComponent_discrepancy_zero
    (X : TopCat.{0}) :
    (affineSingularSubdivisionDiscrepancyChainMap X).f 0 =
      affineSingularSubdivisionPrismComponent X 0 ≫
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d 1 0 := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro x
  rw [iota_affineSingularSubdivisionDiscrepancyChainMap, ← Category.assoc,
    iota_affineSingularSubdivisionPrismComponent]
  simp

/-- 传递后的棱柱在每个正次数上都给出链同伦恒等式。 -/
theorem affineSingularSubdivisionPrismComponent_identity_succ
    (X : TopCat.{0}) (n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X).f (n + 1) =
      ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
          affineSingularSubdivisionPrismComponent X n +
        affineSingularSubdivisionPrismComponent X (n + 1) ≫
          ((TopCat.toSSet.obj X).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
        𝟙 (((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1)) := by
  have h := affineSingularSubdivisionPrismComponent_discrepancy_succ X n
  change (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X).f (n + 1) - 𝟙 _ = _ at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

/-- 传递后的棱柱在零次给出链同伦恒等式。 -/
theorem affineSingularSubdivisionPrismComponent_identity_zero
    (X : TopCat.{0}) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X).f 0 =
      affineSingularSubdivisionPrismComponent X 0 ≫
          ((TopCat.toSSet.obj X).chainComplex
            (AddCommGrpCat.of ℤ)).d 1 0 +
        𝟙 (((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).X 0) := by
  have h := affineSingularSubdivisionPrismComponent_discrepancy_zero X
  change (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X).f 0 - 𝟙 _ = _ at h
  rwa [sub_eq_iff_eq_add] at h

/-- 仅在从 `i` 次到 `i+1` 次的分量上可能非零的同伦族。 -/
noncomputable def affineSingularSubdivisionPrismHom
    (X : TopCat.{0}) (i j : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X i ⟶
      ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X j :=
  if h : j = i + 1 then by
    subst j
    exact affineSingularSubdivisionPrismComponent X i
  else 0

@[simp]
theorem affineSingularSubdivisionPrismHom_succ
    (X : TopCat.{0}) (i : ℕ) :
    affineSingularSubdivisionPrismHom X i (i + 1) =
      affineSingularSubdivisionPrismComponent X i := by
  simp [affineSingularSubdivisionPrismHom]

/-- 在每个拓扑空间的整系数奇异链复形上，仿射重心细分
与恒等映射链同伦。 -/
noncomputable def affineSingularSubdivisionHomotopy
    (X : TopCat.{0}) :
    Homotopy (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X)
      (𝟙 ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ))) where
  hom := affineSingularSubdivisionPrismHom X
  zero i j hij := by
    rw [affineSingularSubdivisionPrismHom]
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
        simp only [affineSingularSubdivisionPrismHom_succ, zero_add,
          HomologicalComplex.id_f]
        exact affineSingularSubdivisionPrismComponent_identity_zero X
    | succ n =>
        rw [Homotopy.dNext_succ_chainComplex,
          Homotopy.prevD_chainComplex]
        simp only [affineSingularSubdivisionPrismHom_succ,
          HomologicalComplex.id_f]
        exact affineSingularSubdivisionPrismComponent_identity_succ X n


end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism

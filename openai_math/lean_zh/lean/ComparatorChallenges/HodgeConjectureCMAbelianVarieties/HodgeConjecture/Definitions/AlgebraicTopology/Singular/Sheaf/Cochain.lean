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
import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.Constant
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Sheaves.Abelian

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Contractible
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Topology.Sheaves.Sheafify

namespace OAI.AlgebraicTopology.Singular.SheafCochain

open _root_.AlgebraicTopology

/-!
# 奇异上链层

本文件构造拓扑空间上的奇异上链预层。在 `n` 次，它在开集
`U` 上的截面构成 `U` 的奇异 `n` 链模的线性对偶。限制映射是
由开集的包含映射诱导的链映射的对偶。将奇异边界对偶化得到
上边界，从而构成上链复形。逐次层化即得奇异上链层
复形。

这些构造是比较奇异上同调与常值层上同调的前提。
对于局部道路连通空间，这里证明了零次的比较结论。
对于正次数，这里证明了一个关于各邻域上原上链的显式条件足以推出该结论。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace

universe u

section
section

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- 设 `R` 为交换环，`X` 为拓扑空间。这个函子将开子集 `U`
映到其奇异链复形 `C_*(U; R)`，该复形的 `n` 次项由连续的奇异
`n` 单纯形自由生成。开集的包含映射诱导相应的链映射。 -/
def openSingularChainComplexFunctor :
    Opens X ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  Opens.toTopCat X ⋙
    (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- 设 `R` 为交换环，`X` 为拓扑空间。给定开子集 `U` 和自然数
`n`，这里的 `C_n(U; R)` 是由从标准
`n` 单纯形到 `U` 的连续映射自由生成的 `R` 模。 -/
abbrev OpenChains (U : (Opens X)ᵒᵖ) (n : ℕ) :=
  (openSingularChainComplexFunctor R X).obj U.unop |>.X n

/-- 设 `R` 为交换环，`X` 为拓扑空间。给定开子集 `U` 和自然数
`n`，这里的奇异上链模 `Hom_R(C_n(U; R), R)` 等价于将 `U` 中的
每个奇异 `n` 单纯形映到 `R` 中某个元素的所有函数所成的模。 -/
abbrev OpenCochains (U : (Opens X)ᵒᵖ) (n : ℕ) :=
  Module.Dual R (OpenChains R X U n)

/-- 设 `R` 为交换环，`X` 为拓扑空间。对自然数 `n`，这个
阿贝尔群预层将开集 `U` 映到 `C^n(U; R) = Hom_R(C_n(U; R), R)`。限制映射
将上链与由开集包含映射诱导的链映射作前复合。 -/
def singularCochainPresheaf (n : ℕ) : TopCat.Presheaf AddCommGrpCat X where
  obj U := AddCommGrpCat.of (OpenCochains R X U n)
  map {U V} i := AddCommGrpCat.ofHom <|
    (((openSingularChainComplexFunctor R X).map i.unop).f n).hom.dualMap.toAddMonoidHom
  map_id U := by
    change AddCommGrpCat.ofHom
        (((((openSingularChainComplexFunctor R X).map (𝟙 U.unop)).f n).hom.dualMap)
          |>.toAddMonoidHom) = 𝟙 _
    rw [(openSingularChainComplexFunctor R X).map_id]
    rfl
  map_comp {U V W} i j := by
    rw [show (i ≫ j).unop = j.unop ≫ i.unop by rfl,
      (openSingularChainComplexFunctor R X).map_comp]
    rfl

/-- 设 `R` 为交换环，`X` 为拓扑空间。这个预层态射将开集 `U` 上的
奇异 `n` 上链 `φ` 映到 `(n+1)` 上链 `φ ∘ ∂`，其中 `∂` 是
单纯形各面映射的交错和。 -/
def singularCochainCoboundary (n : ℕ) :
    singularCochainPresheaf R X n ⟶ singularCochainPresheaf R X (n + 1) where
  app U := AddCommGrpCat.ofHom <|
    ((((openSingularChainComplexFunctor R X).obj U.unop).d
      (n + 1) n).hom.dualMap).toAddMonoidHom
  naturality {U V} i := by
    ext φ
    change OpenCochains R X U n at φ
    apply LinearMap.ext
    intro c
    change φ
        (((((openSingularChainComplexFunctor R X).map i.unop).f n).hom)
          (((openSingularChainComplexFunctor R X).obj V.unop).d (n + 1) n |>.hom c)) =
      φ
        ((((openSingularChainComplexFunctor R X).obj U.unop).d (n + 1) n |>.hom)
          (((openSingularChainComplexFunctor R X).map i.unop).f (n + 1) |>.hom c))
    calc
      _ = φ (ModuleCat.Hom.hom
          (((openSingularChainComplexFunctor R X).obj V.unop).d (n + 1) n ≫
            ((openSingularChainComplexFunctor R X).map i.unop).f n) c) := rfl
      _ = φ (ModuleCat.Hom.hom
          (((openSingularChainComplexFunctor R X).map i.unop).f (n + 1) ≫
            ((openSingularChainComplexFunctor R X).obj U.unop).d (n + 1) n) c) :=
        congrArg (fun f ↦ φ (ModuleCat.Hom.hom f c))
          (((openSingularChainComplexFunctor R X).map i.unop).comm (n + 1) n).symm
      _ = _ := rfl

/-- 相邻两个奇异上边界映射的复合为零。 -/
lemma singularCochainCoboundary_comp (n : ℕ) :
    singularCochainCoboundary R X n ≫ singularCochainCoboundary R X (n + 1) = 0 := by
  apply NatTrans.ext
  funext U
  ext φ
  change OpenCochains R X U n at φ
  apply LinearMap.ext
  intro c
  let K := (openSingularChainComplexFunctor R X).obj U.unop
  have h := K.d_comp_d (n + 2) (n + 1) n
  calc
    _ = φ (ModuleCat.Hom.hom
        (K.d (n + 2) (n + 1) ≫ K.d (n + 1) n) c) := rfl
    _ = φ (ModuleCat.Hom.hom (0 : K.X (n + 2) ⟶ K.X n) c) :=
      congrArg (fun f ↦ φ (ModuleCat.Hom.hom f c)) h
    _ = φ 0 := rfl
    _ = 0 := φ.map_zero

/-- 设 `R` 为交换环，`X` 为拓扑空间。这个非负次预层复形
在 `n` 次的项为 `U ↦ Hom_R(C_n(U; R), R)`，限制映射由开集的
包含映射诱导，上边界为 `φ ↦ φ ∘ ∂`。 -/
def singularCochainPresheafComplex :
    CochainComplex (TopCat.Presheaf AddCommGrpCat X) ℕ :=
  CochainComplex.of
    (singularCochainPresheaf R X)
    (singularCochainCoboundary R X)
    (singularCochainCoboundary_comp R X)

@[simp]
lemma singularCochainPresheafComplex_d (n : ℕ) :
    (singularCochainPresheafComplex R X).d n (n + 1) =
      singularCochainCoboundary R X n := by
  simp [singularCochainPresheafComplex]

/-- 设 `R` 为交换环，`X` 为拓扑空间。给定自然数 `n`，这里将
`U ↦ C^n(U; R)` 视为阿贝尔群预层并作层化。所得层的截面局部可由
奇异上链表示，若两个代表元在更小的邻域上一致，就将它们等同。 -/
def singularCochainSheaf (n : ℕ) : TopCat.Sheaf AddCommGrpCat X :=
  let J := Opens.grothendieckTopology X
  (presheafToSheaf J AddCommGrpCat).obj (singularCochainPresheaf R X n)

/-- 设 `R` 为交换环，`X` 为拓扑空间。将奇异上边界
`φ ↦ φ ∘ ∂` 层化，即得从 `n` 次奇异上链层到
`n+1` 次奇异上链层的这个态射。 -/
def singularCochainSheafCoboundary (n : ℕ) :
    singularCochainSheaf R X n ⟶ singularCochainSheaf R X (n + 1) :=
  let J := Opens.grothendieckTopology X
  (presheafToSheaf J AddCommGrpCat).map (singularCochainCoboundary R X n)

/-- 设 `R` 为交换环，`X` 为拓扑空间。这个非负次阿贝尔群层复形
由 `U ↦ C^n(U; R)` 逐次层化得到。其微分
由奇异上边界 `φ ↦ φ ∘ ∂` 诱导。 -/
def singularCochainSheafComplex :
    CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℕ :=
  let J := Opens.grothendieckTopology X
  ((presheafToSheaf J AddCommGrpCat).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (singularCochainPresheafComplex R X)

@[simp]
lemma singularCochainSheafComplex_d (n : ℕ) :
    (singularCochainSheafComplex R X).d n (n + 1) =
      singularCochainSheafCoboundary R X n := by
  change (presheafToSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat).map
        ((singularCochainPresheafComplex R X).d n (n + 1)) = _
  rw [singularCochainPresheafComplex_d]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- 设 `R` 为交换环，`X` 为拓扑空间。这个从奇异上链
预层复形到其逐次层化的映射，将开集上的每条上链映到由其
局部的芽所表示的截面。它与奇异上边界可交换。 -/
noncomputable def singularCochainSheafificationUnit :
    singularCochainPresheafComplex R X ⟶
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
        (ComplexShape.up ℕ) |>.obj (singularCochainSheafComplex R X) where
  f n := toSheafify (Opens.grothendieckTopology X)
    (singularCochainPresheaf R X n)
  comm' i j hij := by
    obtain rfl := hij
    rw [Functor.mapHomologicalComplex_obj_d, singularCochainPresheafComplex_d,
      singularCochainSheafComplex_d]
    dsimp [singularCochainSheafCoboundary, singularCochainSheaf]
    exact (toSheafify_naturality (Opens.grothendieckTopology X)
      (singularCochainCoboundary R X i)).symm

/-- 设 `R` 为交换环，`S` 为单纯集。这个从 `S` 的零次链构成的自由模
到 `R` 的线性映射将各系数相加，因而将每个顶点映到 `1`。 -/
def simplicialZeroAugmentation (S : SSet.{u}) :
    (S.chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R R :=
  Limits.Sigma.desc (fun _ ↦ 𝟙 _)

@[reassoc (attr := simp)]
lemma ιChainComplex_comp_simplicialZeroAugmentation (S : SSet.{u})
    (σ : S.obj (.op ⟨0⟩)) :
    S.ιChainComplex σ ≫ simplicialZeroAugmentation R S = 𝟙 _ :=
  Limits.Sigma.ι_comp_desc (fun _ ↦ 𝟙 (ModuleCat.of R R)) σ

/-- 零次链的增广映射关于单纯集具有自然性。 -/
lemma simplicialZeroAugmentation_naturality {S T : SSet.{u}} (f : S ⟶ T) :
    (SSet.chainComplexMap f (ModuleCat.of R R)).f 0 ≫
      simplicialZeroAugmentation R T = simplicialZeroAugmentation R S := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f,
    ιChainComplex_comp_simplicialZeroAugmentation,
    ιChainComplex_comp_simplicialZeroAugmentation]

/-- 一次链的单纯边界经增广后为零。 -/
lemma simplicialBoundary_comp_zeroAugmentation (S : SSet.{u}) :
    (S.chainComplex (ModuleCat.of R R)).d 1 0 ≫
      simplicialZeroAugmentation R S = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp

/-- 设 `R` 为交换环，`X` 为拓扑空间。对开集 `U`，这个映射 `C_0(U; R)
→ R` 将 `U` 的每个点视作奇异零单纯形并映到 `1`，对有限链则
将各系数相加。 -/
def openZeroAugmentation (U : (Opens X)ᵒᵖ) :
    OpenChains R X U 0 ⟶ ModuleCat.of R R :=
  simplicialZeroAugmentation R <|
    TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)

/-- 开子集的限制与零次链的增广映射可交换。 -/
lemma openZeroAugmentation_naturality {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    ((openSingularChainComplexFunctor R X).map i.unop).f 0 ≫
      openZeroAugmentation R X U = openZeroAugmentation R X V :=
  simplicialZeroAugmentation_naturality R
    (TopCat.toSSet.map ((Opens.toTopCat X).map i.unop))

/-- 开集上的奇异一次链的边界经增广后为零。 -/
lemma openBoundary_comp_zeroAugmentation (U : (Opens X)ᵒᵖ) :
    ((openSingularChainComplexFunctor R X).obj U.unop).d 1 0 ≫
      openZeroAugmentation R X U = 0 :=
  simplicialBoundary_comp_zeroAugmentation R
    (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop))

/-- 设 `R` 为交换环，`X` 为拓扑空间。对开集 `U`，这个线性映射
将 `r ∈ R` 映到 `U` 上在每一点取常值 `r` 的奇异零次上链。 -/
def constantSingularZeroCochain (U : (Opens X)ᵒᵖ) :
    R →+ OpenCochains R X U 0 where
  toFun r := r • (openZeroAugmentation R X U).hom
  map_zero' := LinearMap.ext fun c ↦ by simp
  map_add' r s := LinearMap.ext fun c ↦ by simp [add_smul]

/-- 设 `R` 为交换环，`X` 为拓扑空间。这个预层态射将常值预层 `R`
在每个开集 `U` 上的元素 `r` 映到在 `U` 的每一点
都取值 `r` 的奇异零次上链。 -/
def constantsToSingularCochainZero :
    𝓒ᵖ(X; R) ⟶ singularCochainPresheaf R X 0 where
  app U := AddCommGrpCat.ofHom (constantSingularZeroCochain R X U)
  naturality {U V} i := by
    ext r
    change R at r
    apply LinearMap.ext
    intro c
    dsimp [_root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.Presheaf.const, constantSingularZeroCochain,
      singularCochainPresheaf]
    exact congrArg (r * ·) <| congrArg (fun f ↦ f.hom c) <|
      (openZeroAugmentation_naturality R X i).symm

/-- 常值零次上链的上边界为零。 -/
lemma constantsToSingularCochainZero_comp_coboundary :
    constantsToSingularCochainZero R X ≫ singularCochainCoboundary R X 0 = 0 := by
  apply NatTrans.ext
  funext U
  ext r
  change R at r
  apply LinearMap.ext
  intro c
  change r * (openZeroAugmentation R X U).hom
      ((((openSingularChainComplexFunctor R X).obj U.unop).d 1 0).hom c) = 0
  have hc : (openZeroAugmentation R X U).hom
      ((((openSingularChainComplexFunctor R X).obj U.unop).d 1 0).hom c) = 0 := by
    calc
      _ = ModuleCat.Hom.hom
          (((openSingularChainComplexFunctor R X).obj U.unop).d 1 0 ≫
            openZeroAugmentation R X U) c := rfl
      _ = ModuleCat.Hom.hom
          (0 : OpenChains R X U 1 ⟶ ModuleCat.of R R) c :=
        congrArg (fun f ↦ f.hom c) (openBoundary_comp_zeroAugmentation R X U)
      _ = 0 := rfl
  rw [hc, mul_zero]

/-- 设 `R` 为交换环，`X` 为拓扑空间。这个从常值层
`R_X` 到奇异零次上链的层化的层态射，将局部常值函数映到
它作为零次上链所确定的各个芽。 -/
def constantsToSingularCochainZeroSheaf :
    𝓒(X; R) ⟶ singularCochainSheaf R X 0 :=
  let J := Opens.grothendieckTopology X
  (presheafToSheaf J AddCommGrpCat).map (constantsToSingularCochainZero R X)

/-- 常值截面在层化后的奇异上边界映射下的像为零。 -/
lemma constantsToSingularCochainZeroSheaf_comp_coboundary :
    constantsToSingularCochainZeroSheaf R X ≫
      singularCochainSheafCoboundary R X 0 = 0 := by
  let J := Opens.grothendieckTopology X
  change (presheafToSheaf J AddCommGrpCat).map
      (constantsToSingularCochainZero R X) ≫
    (presheafToSheaf J AddCommGrpCat).map
      (singularCochainCoboundary R X 0) = 0
  rw [← Functor.map_comp, constantsToSingularCochainZero_comp_coboundary,
    Functor.map_zero]

/-- 设 `R` 为交换环，`X` 为拓扑空间。这个从集中在零次的常值层
`R_X` 到层化后的奇异上链复形的映射，将局部常值
函数作为零次上链嵌入。源复形的所有正次分量均为零。 -/
def constantsToSingularCochainSheafComplex :
    (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat X)).obj
        𝓒(X; R) ⟶ singularCochainSheafComplex R X :=
  (CochainComplex.fromSingle₀Equiv (singularCochainSheafComplex R X)
    𝓒(X; R)).symm
      ⟨constantsToSingularCochainZeroSheaf R X, by
        rw [singularCochainSheafComplex_d]
        exact constantsToSingularCochainZeroSheaf_comp_coboundary R X⟩

end
end

end

end OAI.AlgebraicTopology.Singular.SheafCochain

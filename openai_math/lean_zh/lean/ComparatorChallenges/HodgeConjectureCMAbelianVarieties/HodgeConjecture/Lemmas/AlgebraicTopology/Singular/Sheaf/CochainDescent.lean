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
import HodgeConjecture.Mathlib.Geometry.Convex.StdSimplexMetric

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.Cochain
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Sheaves.Flasque

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainFlasque
import Mathlib.Topology.Sheaves.SheafOfFunctions

namespace OAI.AlgebraicTopology.Singular.SheafCochainDescent

/-!
# 奇异上链的下降

各次奇异上链就是奇异单纯形上的任意函数。由此可知，
相容的原始上链可以粘合，第一次加号构造的截面有整体的原始上链代表，
且第一次加号构造所得预层具有松性。一般而言，第一次加号构造只给出
到分离预层范畴的反射。因此，其松性并不能给出层层面的无环性定理或
导出整体截面的比较定理。

在零次处，奇异单纯形就是点，原始预层已经是全体函数组成的
层。因此，其层化在零次处为松层。这里并未断言第二次加号构造
或抽象层化在正次数上具有松性。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace
open scoped Simplicial

universe u

section
section

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- 开子集中的奇异 `n` 单纯形。 -/
abbrev OpenSimplex (U : (Opens X)ᵒᵖ) (n : ℕ) :=
  (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).obj
    (Opposite.op (SimplexCategory.mk n))

/-- 由一个系数为一的单纯形组成的奇异链。 -/
noncomputable def singularChainOfSimplex (U : (Opens X)ᵒᵖ) (n : ℕ)
    (s : OpenSimplex X U n) : _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenChains R X U n :=
  (Sigma.ι (fun _ : OpenSimplex X U n ↦ ModuleCat.of R R) s).hom 1

/-- 在每个作为基向量的单纯形上对奇异上链求值。 -/
def singularCochainToSimplexFunction (U : (Opens X)ᵒᵖ) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U n →ₗ[R] (OpenSimplex X U n → R) where
  toFun φ s := φ (singularChainOfSimplex R X U n s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 由奇异上链在各基单纯形上的取值构造该上链。 -/
noncomputable def singularCochainOfSimplexFunction (U : (Opens X)ᵒᵖ) (n : ℕ) :
    (OpenSimplex X U n → R) →ₗ[R] _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U n where
  toFun f :=
    ((Sigma.desc fun s ↦ ModuleCat.ofHom <|
        (LinearMap.ringLmapEquivSelf R R R).symm (f s)).hom :
      Module.Dual R
        ((sigmaObj (C := ModuleCat.{u} R)
          fun _ : OpenSimplex X U n ↦ ModuleCat.of R R) : Type u))
  map_add' f g := by
    change (Sigma.desc fun s : OpenSimplex X U n ↦ ModuleCat.ofHom <|
      (LinearMap.ringLmapEquivSelf R R R).symm ((f + g) s)).hom =
      ((Sigma.desc fun s : OpenSimplex X U n ↦ ModuleCat.ofHom <|
          (LinearMap.ringLmapEquivSelf R R R).symm (f s)) +
        (Sigma.desc fun s : OpenSimplex X U n ↦ ModuleCat.ofHom <|
          (LinearMap.ringLmapEquivSelf R R R).symm (g s))).hom
    exact congrArg ModuleCat.Hom.hom <| Sigma.hom_ext _ _ fun s ↦ by
      rw [Preadditive.comp_add, Sigma.ι_comp_desc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change r * (f s + g s) = r * f s + r * g s
      exact mul_add r (f s) (g s)
  map_smul' a f := by
    change (Sigma.desc fun s : OpenSimplex X U n ↦ ModuleCat.ofHom <|
      (LinearMap.ringLmapEquivSelf R R R).symm ((a • f) s)).hom =
      (a • (Sigma.desc fun s : OpenSimplex X U n ↦ ModuleCat.ofHom <|
        (LinearMap.ringLmapEquivSelf R R R).symm (f s))).hom
    exact congrArg ModuleCat.Hom.hom <| Sigma.hom_ext _ _ fun s ↦ by
      rw [Linear.comp_smul, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change r * (a * f s) = a * (r * f s)
      ring

@[simp]
lemma singularCochainToSimplexFunction_ofFunction (U : (Opens X)ᵒᵖ) (n : ℕ)
    (f : OpenSimplex X U n → R) :
    singularCochainToSimplexFunction R X U n
      (singularCochainOfSimplexFunction R X U n f) = f := by
  ext s
  change (ModuleCat.Hom.hom
    (Sigma.ι (fun _ : OpenSimplex X U n ↦ ModuleCat.of R R) s ≫
      Sigma.desc (fun t : OpenSimplex X U n ↦ ModuleCat.ofHom <|
        (LinearMap.ringLmapEquivSelf R R R).symm (f t)))) 1 = f s
  rw [Sigma.ι_comp_desc]
  exact (LinearMap.ringLmapEquivSelf R R R).apply_symm_apply (f s)

@[simp]
lemma singularCochainOfSimplexFunction_toFunction (U : (Opens X)ᵒᵖ) (n : ℕ)
    (φ : _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U n) :
    singularCochainOfSimplexFunction R X U n
      (singularCochainToSimplexFunction R X U n φ) = φ := by
  change Module.Dual R
    ((sigmaObj (C := ModuleCat.{u} R)
      fun _ : OpenSimplex X U n ↦ ModuleCat.of R R) : Type u) at φ
  change (Sigma.desc (fun s : OpenSimplex X U n ↦ ModuleCat.ofHom <|
      (LinearMap.ringLmapEquivSelf R R R).symm
        (φ ((Sigma.ι (fun _ : OpenSimplex X U n ↦ ModuleCat.of R R) s).hom 1)))).hom = φ
  exact congrArg ModuleCat.Hom.hom <| Sigma.hom_ext _ _ fun s ↦ by
    rw [Sigma.ι_comp_desc]
    apply ModuleCat.hom_ext
    change (LinearMap.ringLmapEquivSelf R R R).symm
      (φ ((Sigma.ι (fun _ : OpenSimplex X U n ↦ ModuleCat.of R R) s).hom 1)) =
      (Sigma.ι (fun _ : OpenSimplex X U n ↦ ModuleCat.of R R) s ≫ ModuleCat.ofHom φ).hom
    apply (LinearMap.ringLmapEquivSelf R R R).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl

/-- 奇异上链恰好就是奇异单纯形上的任意函数。 -/
noncomputable def singularCochainEquivSimplexFunction (U : (Opens X)ᵒᵖ) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U n ≃ₗ[R] (OpenSimplex X U n → R) :=
  LinearEquiv.ofLinearMap (singularCochainToSimplexFunction R X U n)
    (singularCochainOfSimplexFunction R X U n)
    (by
      ext f s
      exact congrFun (singularCochainToSimplexFunction_ofFunction R X U n f) s)
    (by
      ext φ c
      exact congrArg (fun f ↦ f c)
        (singularCochainOfSimplexFunction_toFunction R X U n φ))

/-- 开子集的包含映射将一个奇异单纯形映到较大开子集中的
同一单纯形。 -/
def openSimplexMap {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (n : ℕ) :
    OpenSimplex X V n → OpenSimplex X U n :=
  (TopCat.toSSet.map ((Opens.toTopCat X).map i.unop)).app
    (Opposite.op (SimplexCategory.mk n))

/-- 作为基向量的奇异链关于开子集的包含映射具有自然性。 -/
lemma singularChainOfSimplex_naturality {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (n : ℕ) (s : OpenSimplex X V n) :
    (((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i.unop).f n).hom
        (singularChainOfSimplex R X V n s) =
      singularChainOfSimplex R X U n (openSimplexMap X i n s) := by
  have hs := SSet.ι_chainComplexMap_f _ _
    (TopCat.toSSet.map ((Opens.toTopCat X).map i.unop))
    (ModuleCat.of R R) s
  exact congrArg (fun g ↦ g.hom 1) hs

/-- 在上链的函数模型下，限制就是与奇异单纯形上的包含映射
作预复合。 -/
lemma singularCochainToSimplexFunction_naturality
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (n : ℕ)
    (φ : _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U n) :
    singularCochainToSimplexFunction R X V n
        ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map i φ) =
      (singularCochainToSimplexFunction R X U n φ) ∘
        openSimplexMap X i n := by
  ext s
  change φ ((((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i.unop).f n).hom
    (singularChainOfSimplex R X V n s)) =
    φ (singularChainOfSimplex R X U n (openSimplexMap X i n s))
  rw [singularChainOfSimplex_naturality]

/-- 若两个开子集中的单纯形映入包含这两个开子集的开集后相等，则它们有一个
到交集的共同提升。 -/
lemma exists_openSimplex_inf_of_eq {U A B : Opens X} (i : A ⟶ U) (j : B ⟶ U)
    (n : ℕ) (s : OpenSimplex X (.op A) n) (t : OpenSimplex X (.op B) n)
    (h : openSimplexMap X i.op n s = openSimplexMap X j.op n t) :
    ∃ r : OpenSimplex X (.op (A ⊓ B)) n,
      openSimplexMap X (homOfLE inf_le_left).op n r = s ∧
        openSimplexMap X (homOfLE inf_le_right).op n r = t := by
  let m := Opposite.op (SimplexCategory.mk n)
  let fs := (TopCat.of A).toSSetObjEquiv m s
  let ft := (TopCat.of B).toSSetObjEquiv m t
  have hst : ∀ z, (fs z).1 = (ft z).1 := fun z ↦
    congrArg Subtype.val (congrArg (fun q ↦ (TopCat.of U).toSSetObjEquiv m q z) h)
  let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), TopCat.of ↑(A ⊓ B)) :=
    ⟨fun z ↦ ⟨(fs z).1, (fs z).2, by rw [hst z]; exact (ft z).2⟩,
      Continuous.subtype_mk
        (continuous_subtype_val.comp fs.continuous) _⟩
  let r : OpenSimplex X (.op (A ⊓ B)) n :=
    (TopCat.of ↑(A ⊓ B)).toSSetObjEquiv m |>.symm f
  refine ⟨r, ?_, ?_⟩
  · apply (TopCat.of A).toSSetObjEquiv m |>.injective
    ext z
    rfl
  · apply (TopCat.of B).toSSetObjEquiv m |>.injective
    ext z
    exact hst z

/-- 任意一族开子集上的相容上链可延拓为包含这些子集的开集上的
一条上链。相容性通过将基单纯形映入该
开集后所得的关系来表述。 -/
lemma exists_openCochain_of_compatibleOnSimplexBasis
    {U : (Opens X)ᵒᵖ} {ι : Type*} (V : ι → (Opens X)ᵒᵖ)
    (e : ∀ i, U ⟶ V i) (n : ℕ) (φ : ∀ i, _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X (V i) n)
    (hφ : ∀ (i j) (s : OpenSimplex X (V i) n) (t : OpenSimplex X (V j) n),
      openSimplexMap X (e i) n s = openSimplexMap X (e j) n t →
        singularCochainToSimplexFunction R X (V i) n (φ i) s =
          singularCochainToSimplexFunction R X (V j) n (φ j) t) :
    ∃ ψ : _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U n,
      ∀ i, (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map (e i) ψ = φ i := by
  classical
  let Lift (s : OpenSimplex X U n) :=
    Σ i, {t : OpenSimplex X (V i) n // openSimplexMap X (e i) n t = s}
  let f : OpenSimplex X U n → R := fun s ↦
    if hs : Nonempty (Lift s) then
      singularCochainToSimplexFunction R X (V hs.some.1) n (φ hs.some.1) hs.some.2
    else 0
  refine ⟨singularCochainOfSimplexFunction R X U n f, fun i ↦ ?_⟩
  apply (singularCochainEquivSimplexFunction R X (V i) n).injective
  change singularCochainToSimplexFunction R X (V i) n
      ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map (e i)
        (singularCochainOfSimplexFunction R X U n f)) =
    singularCochainToSimplexFunction R X (V i) n (φ i)
  ext s
  rw [singularCochainToSimplexFunction_naturality,
    singularCochainToSimplexFunction_ofFunction]
  change f (openSimplexMap X (e i) n s) = _
  let w : Lift (openSimplexMap X (e i) n s) := ⟨i, s, rfl⟩
  dsimp only [f]
  split
  · next hs =>
      exact hφ hs.some.1 i hs.some.2 s
        (hs.some.2.property.trans w.2.property.symm)
  · next hs => exact (hs ⟨w⟩).elim

/-- 覆盖筛上的相容奇异上链族是被覆盖开集上同一条
上链的各个限制。 -/
lemma exists_openCochain_of_meq {U : Opens X}
    (S : (Opens.grothendieckTopology X).Cover U)
    (n : ℕ) (x : Meq (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n) S) :
    ∃ φ : _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X (.op U) n,
      ∀ I : S.Arrow, (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map I.f.op φ = x I := by
  apply exists_openCochain_of_compatibleOnSimplexBasis R X
    (fun I : S.Arrow ↦ .op I.Y) (fun I ↦ I.f.op) n (fun I ↦ x I)
  intro I J s t hst
  obtain ⟨r, hrs, hrt⟩ := exists_openSimplex_inf_of_eq X I.f J.f n s t hst
  let rel : S.Relation := GrothendieckTopology.Cover.Relation.mk'
    { Z := I.Y ⊓ J.Y
      g₁ := homOfLE inf_le_left
      g₂ := homOfLE inf_le_right }
  have hrel := congrArg
    (fun ψ ↦ singularCochainToSimplexFunction R X (.op (I.Y ⊓ J.Y)) n ψ r)
    (x.condition rel)
  have hl := congrFun (singularCochainToSimplexFunction_naturality R X
    (homOfLE inf_le_left).op n (x I)) r
  have hr := congrFun (singularCochainToSimplexFunction_naturality R X
    (homOfLE inf_le_right).op n (x J)) r
  calc
    _ = singularCochainToSimplexFunction R X (.op I.Y) n (x I)
        (openSimplexMap X (homOfLE inf_le_left).op n r) := by rw [hrs]
    _ = singularCochainToSimplexFunction R X (.op (I.Y ⊓ J.Y)) n
        ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map
          (homOfLE inf_le_left).op (x I)) r := hl.symm
    _ = singularCochainToSimplexFunction R X (.op (I.Y ⊓ J.Y)) n
        ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map
          (homOfLE inf_le_right).op (x J)) r := hrel
    _ = singularCochainToSimplexFunction R X (.op J.Y) n (x J)
        (openSimplexMap X (homOfLE inf_le_right).op n r) := hr
    _ = _ := by rw [hrt]

/-- 第一次加号构造的每个截面都可用整个开集上的一条上链
表示。采用这种逐点表述，就不必把加号映射庞大的范畴论类型
展开为 `Function.Surjective` 命题。 -/
lemma singularCochain_toPlus_exists_rep (U : Opens X) (n : ℕ)
    (y : ToType (((Opens.grothendieckTopology X).plusObj
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).obj (.op U))) :
    ∃ φ : _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X (.op U) n,
      ((Opens.grothendieckTopology X).toPlus
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).app (.op U) φ = y := by
  obtain ⟨S, x, hy⟩ := GrothendieckTopology.Plus.exists_rep y
  obtain ⟨φ, hφ⟩ := exists_openCochain_of_meq R X S n x
  let φ' : ToType ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).obj (.op U)) := φ
  refine ⟨φ', ?_⟩
  rw [hy]
  calc
    _ = GrothendieckTopology.Plus.mk (Meq.mk S φ') :=
      GrothendieckTopology.Plus.toPlus_mk S φ'
    _ = GrothendieckTopology.Plus.mk x := by
      congr 1
      ext I
      exact hφ I

/-- 奇异上链预层的第一次加号构造所得预层具有松性。尽管它一般只是
分离预层，但其每个截面都有整体上链代表，
所以原始上链的延拓性质可推出它的所有限制映射均为满射。 -/
instance singularCochainPlus_isFlasque (n : ℕ) :
    TopCat.Presheaf.IsFlasque
      ((Opens.grothendieckTopology X).plusObj
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)) where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    obtain ⟨φV, hφV⟩ := singularCochain_toPlus_exists_rep R X V.unop n y
    obtain ⟨φU, hφU⟩ := _root_.OAI.AlgebraicTopology.Singular.SheafCochainFlasque.openSingularCochainRestriction_surjective R X i n φV
    refine ⟨((Opens.grothendieckTopology X).toPlus
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).app U φU, ?_⟩
    rw [← ConcreteCategory.comp_apply,
      ← ((Opens.grothendieckTopology X).toPlus
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).naturality i,
      ConcreteCategory.comp_apply, hφU, hφV]

/-- 与开子集中的一个点对应的零次奇异链。 -/
noncomputable def singularZeroChainOfPoint (U : (Opens X)ᵒᵖ) (x : U.unop) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenChains R X U 0 :=
  singularChainOfSimplex R X U 0
    ((@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop)).symm x)

/-- 点所对应的零次链关于开子集的包含映射具有自然性。 -/
lemma singularZeroChainOfPoint_naturality {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (x : V.unop) :
    (((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i.unop).f 0).hom
        (singularZeroChainOfPoint R X V x) =
      singularZeroChainOfPoint R X U (i.unop x) := by
  let f := TopCat.toSSet.map ((Opens.toTopCat X).map i.unop)
  let s := (@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj V.unop)).symm x
  have hs := SSet.ι_chainComplexMap_f _ _ f (ModuleCat.of R R) s
  exact congrArg (fun g ↦ g.hom 1) hs

/-- 在每个点所对应的链上对零次奇异上链求值。 -/
def singularZeroCochainToFunction (U : (Opens X)ᵒᵖ) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U 0 →ₗ[R] (U.unop → R) where
  toFun φ x := singularCochainToSimplexFunction R X U 0 φ
    ((@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop)).symm x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 零次上链的求值与限制到开子集可交换。 -/
lemma singularZeroCochainToFunction_naturality {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (φ : _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U 0) :
    singularZeroCochainToFunction R X V ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X 0).map i φ) =
      fun x ↦ singularZeroCochainToFunction R X U φ (i.unop x) := by
  ext x
  change φ ((((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i.unop).f 0).hom
    (singularZeroChainOfPoint R X V x)) =
    φ (singularZeroChainOfPoint R X U (i.unop x))
  rw [singularZeroChainOfPoint_naturality]

/-- 沿点与奇异零单纯形之间的典范等价转移定义在点上的
函数，构造一条零次奇异上链。 -/
noncomputable def singularZeroCochainOfFunction (U : (Opens X)ᵒᵖ) :
    (U.unop → R) →ₗ[R] _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U 0 where
  toFun f := singularCochainOfSimplexFunction R X U 0
    (f ∘ (@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop)))
  map_add' f g := by
    rw [← map_add]
    rfl
  map_smul' a f := by
    rw [← map_smul]
    rfl

@[simp]
lemma singularZeroCochainToFunction_ofFunction (U : (Opens X)ᵒᵖ) (f : U.unop → R) :
    singularZeroCochainToFunction R X U (singularZeroCochainOfFunction R X U f) = f := by
  ext x
  change singularCochainToSimplexFunction R X U 0
      (singularCochainOfSimplexFunction R X U 0
        (f ∘ (@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop))))
      ((@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop)).symm x) = f x
  rw [congrFun (singularCochainToSimplexFunction_ofFunction R X U 0 _) _]
  exact congrArg f
    ((@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop)).apply_symm_apply x)

@[simp]
lemma singularZeroCochainOfFunction_toFunction (U : (Opens X)ᵒᵖ)
    (φ : _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U 0) :
    singularZeroCochainOfFunction R X U (singularZeroCochainToFunction R X U φ) = φ := by
  change singularCochainOfSimplexFunction R X U 0
      ((singularZeroCochainToFunction R X U φ) ∘
        (@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop))) = φ
  have hfun :
      (singularZeroCochainToFunction R X U φ) ∘
          (@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop)) =
        singularCochainToSimplexFunction R X U 0 φ := by
    ext s
    change singularCochainToSimplexFunction R X U 0 φ
      ((@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop)).symm
        ((@TopCat.toSSetObj₀Equiv.{u} ((Opens.toTopCat X).obj U.unop)) s)) = _
    rw [Equiv.symm_apply_apply]
  rw [hfun, singularCochainOfSimplexFunction_toFunction]

/-- 将适用于任意次数的上链与单纯形上函数之间的等价特化到零次，
再沿 Mathlib 给出的零单纯形与点之间的等价转移，就得到零次奇异上链的描述。 -/
noncomputable def singularZeroCochainEquivFunction (U : (Opens X)ᵒᵖ) :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.OpenCochains R X U 0 ≃ₗ[R] (U.unop → R) :=
  LinearEquiv.ofLinearMap (singularZeroCochainToFunction R X U)
    (singularZeroCochainOfFunction R X U)
    (by
      ext f x
      exact congrFun (singularZeroCochainToFunction_ofFunction R X U f) x)
    (by
      ext φ c
      exact congrArg (fun f ↦ f c) (singularZeroCochainOfFunction_toFunction R X U φ))

/-- 任意 `R` 值函数构成的加法群预层，其限制映射沿开子集的
包含映射给出。 -/
def functionPresheaf : TopCat.Presheaf AddCommGrpCat X where
  obj U := AddCommGrpCat.of (U.unop → R)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f ↦ f ∘ i.unop
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 零次奇异上链预层就是任意函数构成的预层。 -/
noncomputable def singularZeroCochainPresheafIsoFunction :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X 0 ≅ functionPresheaf R X :=
  NatIso.ofComponents
    (fun U ↦ (singularZeroCochainEquivFunction R X U).toAddEquiv.toAddCommGrpIso)
    (fun i ↦ by
      ext φ
      funext x
      exact congrFun (singularZeroCochainToFunction_naturality R X i φ) x)

/-- 任意 `R` 值函数构成一个加法群层。 -/
lemma functionPresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (functionPresheaf R X) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat)]
  exact TopCat.Presheaf.toType_isSheaf X R

/-- 零次奇异上链预层本身已是层。 -/
lemma singularCochainPresheaf_zero_isSheaf :
    TopCat.Presheaf.IsSheaf (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X 0) :=
  (TopCat.Presheaf.isSheaf_iso_iff
    (singularZeroCochainPresheafIsoFunction R X)).mpr
      (functionPresheaf_isSheaf R X)

/-- 层化不改变零次奇异上链预层。 -/
noncomputable instance singularCochainPresheaf_zero_toSheafify_isIso :
    IsIso (toSheafify (Opens.grothendieckTopology X)
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X 0)) :=
  CategoryTheory.isIso_toSheafify (Opens.grothendieckTopology X)
    (singularCochainPresheaf_zero_isSheaf R X)

/-- 零次奇异上链层是松层。 -/
instance singularCochainSheaf_zero_isFlasque :
    TopCat.Sheaf.IsFlasque (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheaf R X 0) where
  epi {U V} i := by
    let J := Opens.grothendieckTopology X
    let P := _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X 0
    let η := toSheafify J P
    let : IsIso η := singularCochainPresheaf_zero_toSheafify_isIso R X
    change Epi ((CategoryTheory.sheafify J P).map i)
    have hcomp : Epi (η.app U ≫ (CategoryTheory.sheafify J P).map i) := by
      rw [← η.naturality i]
      infer_instance
    exact CategoryTheory.epi_of_epi (η.app U)
      ((CategoryTheory.sheafify J P).map i)

end
end

end

end OAI.AlgebraicTopology.Singular.SheafCochainDescent

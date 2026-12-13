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
import HodgeConjecture.Mathlib.AlgebraicTopology.SimplicialSet.ChainComplexSplit
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology

import Mathlib.Algebra.Homology.HomologicalComplexAbelian

namespace OAI.AlgebraicTopology.Singular.CohomologyTo

open _root_.AlgebraicTopology

/-!
# 交换环上的奇异上同调

以下引理涉及此模块中的定义，见
`HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology`。

上同调是对偶上链复形的同调，因此上同调类
与同调类的配对通过泛系数等价
`cohomologyEquivDualHomology` 给出。下文的 `_apply` 引理说明该配对具有自然性。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory Limits

universe u

section
section

/-- 连续映射诱导的奇异链映射。 -/
abbrev singularChainComplexMap (R : Type u) [CommRing R] {X Y : TopCat.{u}} (f : X ⟶ Y) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.SingularChainComplex R X ⟶ _root_.OAI.AlgebraicTopology.Singular.Cohomology.SingularChainComplex R Y :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f

/-- 设 `X` 为拓扑空间，`R` 为交换环。奇异上链复形
`C^•(X;R)` 的 `n` 次项为 `Hom_R(C_n(X;R),R)`，其中 `C_n` 是以奇异
`n` 单纯形为基的自由模。其上边界将 `φ` 映到 `φ ∘ ∂`，其中 `∂` 为奇异链的边界算子。 -/
abbrev SingularCochainComplex (R : Type u) [CommRing R] (X : TopCat.{u}) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex (_root_.OAI.AlgebraicTopology.Singular.Cohomology.SingularChainComplex R X))

/-- `C^n(X; R)` 是奇异 `n` 上链所成的模，其底空间为 `X`，系数环为 `R`。 -/
scoped notation:max "C^" n:max "(" Y "; " R ")" =>
  HomologicalComplex.X (SingularCochainComplex R Y) n

/-- 连续映射诱导的奇异上链映射，由相应链映射对偶化得到。 -/
abbrev singularCochainComplexMap (R : Type u) [CommRing R] {X Y : TopCat.{u}} (f : X ⟶ Y) :
    SingularCochainComplex R Y ⟶ SingularCochainComplex R X :=
  _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap (singularChainComplexMap R f)

/-- 设 `X` 为拓扑空间，`R` 为交换环。奇异上同调 `H^n(X;R)` 为
`ker(δ : C^n → C^{n+1}) / im(δ : C^{n-1} → C^n)`，其中 `C^n = Hom_R(C_n(X;R),R)` 且 `δφ = φ ∘
∂`。在零次处，分母为零。 -/
abbrev Cohomology (R : Type u) [CommRing R] (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} R :=
  (SingularCochainComplex R X).homology n

/-- `H^n(X; R)` 是 `X` 的 `n` 次奇异上同调，系数取值于 `R`。 -/
scoped notation:max "H^" n:max "(" X "; " R ")" => _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.Cohomology R X n

/-- 奇异上同调上的拉回，由对偶化的链映射诱导。 -/
def cohomologyMap (R : Type u) [CommRing R] {X Y : TopCat.{u}} (n : ℕ) (f : X ⟶ Y) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.Cohomology R Y n →ₗ[R] _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.Cohomology R X n :=
  (HomologicalComplex.homologyMap (singularCochainComplexMap R f) n).hom

/-- 设 `X` 为拓扑空间，`R` 为域。这个线性同构 `H^n(X;R) ≅
Hom_R(H_n(X;R),R)` 将奇异上同调类 `[φ]` 映到同调类上的泛函 `[c] ↦ φ(c)`。
这就是域上的泛系数同构。 -/
def cohomologyEquivDualHomology (R : Type u) [Field R] (X : TopCat.{u}) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.Cohomology R X n ≃ₗ[R] Module.Dual R (_root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology R X n) :=
  (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualHomologyEquiv (_root_.OAI.AlgebraicTopology.Singular.Cohomology.SingularChainComplex R X)) n

/-- 空间对映射在相对同调上诱导的映射。 -/
def relativeHomologyMap (R : Type u) [CommRing R] {X Y : TopPair.{u}} (n : ℕ)
    (f : X ⟶ Y) : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R X n →ₗ[R] _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R Y n :=
  ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor R n).map f).hom

/-- 从绝对同调到相对同调的商映射。 -/
def relativeHomologyProjection (R : Type u) [CommRing R] (X : TopPair.{u}) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology R X.fst n ⟶ _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R X n :=
  HomologicalComplex.homologyMap (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X) n

/-- 从相对上同调到绝对上同调的典范映射，由绝对链到相对链的
投影的对偶诱导。 -/
def relativeCohomologyToAbsolute (R : Type u) [CommRing R] (X : TopPair.{u}) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R X n →ₗ[R] _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.Cohomology R X.fst n :=
  (HomologicalComplex.homologyMap
    (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X)) n).hom

/-- 设 `X` 为拓扑空间，`R` 为交换环，`Z ⊆ X` 为任意子集。这里将
`H_Z^n(X;R)` 定义为相对奇异上同调 `H^n(X,X \ Z;R)`，计算时取 `R` 线性对偶，
所对偶化的复形为 `C_*(X;R)/C_*(X \ Z;R)`。当 `Z` 闭时，这就是支撑在 `Z` 中的奇异上同调。 -/
abbrev CohomologyWithSupport (R : Type u) [CommRing R] (X : TopCat.{u})
    (Z : Set X) (n : ℕ) : ModuleCat.{u} R :=
  _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R (TopPair.ofSubset Zᶜ) n

/-- `H_[Z]^n(X; R)` 是 `X` 上支撑在 `Z` 中的 `n` 次奇异上同调，
系数取值于 `R`。 -/
scoped notation:max "H_[" Z "]^" n:max "(" X "; " R ")" => _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.CohomologyWithSupport R X Z n

/-- 忘掉支撑在 `Z` 中的条件，将带支撑的类映到通常的奇异上同调。 -/
def forgetSupport (R : Type u) [CommRing R] (X : TopCat.{u}) (Z : Set X) (n : ℕ) :
    CohomologyWithSupport R X Z n →ₗ[R] _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.Cohomology R X n :=
  relativeCohomologyToAbsolute R (TopPair.ofSubset Zᶜ) n

/-- 将连续映射视为关于闭支撑集及其原像的空间对映射。 -/
def preimageSupportPairMap {X Y : TopCat.{u}} (f : X ⟶ Y) (Z : Set Y) :
    TopPair.ofSubset (f ⁻¹' Z)ᶜ ⟶ TopPair.ofSubset Zᶜ :=
  TopPair.ofHom f
    (TopCat.ofHom ⟨fun x => ⟨f x.1, x.2⟩,
      Continuous.subtype_mk (f.hom.continuous.comp continuous_subtype_val) _⟩)
    (by ext x; rfl)

/-- 拉回一个带支撑的上同调类。其支撑沿连续映射拉回。 -/
def cohomologyWithSupportMap (R : Type u) [CommRing R] {X Y : TopCat.{u}}
    (n : ℕ) (f : X ⟶ Y) (Z : Set Y) :
    CohomologyWithSupport R Y Z n →ₗ[R]
      CohomologyWithSupport R X (f ⁻¹' Z) n :=
  _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n (preimageSupportPairMap f Z)

/-- 对支撑集的包含关系 `Z ⊆ W`，将恒等映射视为空间对映射。 -/
def supportInclusionPairMap (X : TopCat.{u}) {Z W : Set X} (h : Z ⊆ W) :
    TopPair.ofSubset Wᶜ ⟶ TopPair.ofSubset Zᶜ :=
  TopPair.ofHom (𝟙 X)
    (TopCat.ofHom ⟨fun x => ⟨x.1, fun hx => x.2 (h hx)⟩, by fun_prop⟩)
    (by ext x; rfl)

/-- 扩大带支撑上同调类所允许的支撑范围。 -/
def enlargeSupport (R : Type u) [CommRing R] (X : TopCat.{u}) {Z W : Set X}
    (h : Z ⊆ W) (n : ℕ) :
    CohomologyWithSupport R X Z n →ₗ[R] CohomologyWithSupport R X W n :=
  _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n (supportInclusionPairMap X h)

end
end

end

noncomputable section

open _root_.CategoryTheory Limits

universe u

section
section

@[simp]
lemma homologyMap_id (R : Type u) [CommRing R] (X : TopCat.{u}) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.homologyMap R n (𝟙 X) = LinearMap.id := by
  calc
    _ = ModuleCat.Hom.hom (𝟙 (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj X)) := congrArg ModuleCat.Hom.hom
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map_id X)
    _ = LinearMap.id := rfl

@[simp]
lemma homologyMap_comp (R : Type u) [CommRing R] {X Y Z : TopCat.{u}} (n : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.homologyMap R n (f ≫ g) = (_root_.OAI.AlgebraicTopology.Singular.Cohomology.homologyMap R n g).comp (_root_.OAI.AlgebraicTopology.Singular.Cohomology.homologyMap R n f) := by
  calc
    _ = ((((singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).map f) ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
            (ModuleCat.of R R)).map g).hom := congrArg ModuleCat.Hom.hom
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map_comp f g)
    _ = _ := rfl

/-- 先拉回上同调类，再与同调类配对，等同于
先将同调类前推，再在目标空间中配对。这说明泛系数等价
具有自然性。 -/
@[simp]
lemma cohomologyEquivDualHomology_cohomologyMap (R : Type u) [Field R] {X Y : TopCat.{u}}
    (n : ℕ) (f : X ⟶ Y) (α : _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.Cohomology R Y n) (z : _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology R X n) :
    cohomologyEquivDualHomology R X n (cohomologyMap R n f α) z =
      cohomologyEquivDualHomology R Y n α (_root_.OAI.AlgebraicTopology.Singular.Cohomology.homologyMap R n f z) :=
  _root_.OAI.Algebra.Homology.LinearDualNaturality.HomologicalComplex.linearDualHomologyEquiv_naturality (singularChainComplexMap R f) n α z

@[simp]
lemma cohomologyMap_id (R : Type u) [CommRing R] (X : TopCat.{u}) (n : ℕ) :
    cohomologyMap R n (𝟙 X) = LinearMap.id := by
  simp [cohomologyMap, singularCochainComplexMap]

@[simp]
lemma cohomologyMap_comp (R : Type u) [CommRing R] {X Y Z : TopCat.{u}} (n : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    cohomologyMap R n (f ≫ g) =
      (cohomologyMap R n f).comp (cohomologyMap R n g) := by
  simp [cohomologyMap, singularCochainComplexMap, HomologicalComplex.homologyMap_comp]

@[simp]
lemma relativeHomologyMap_id (R : Type u) [CommRing R] (X : TopPair.{u}) (n : ℕ) :
    relativeHomologyMap R n (𝟙 X) = LinearMap.id := by
  calc
    _ = ModuleCat.Hom.hom (𝟙 ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor R n).obj X)) :=
      congrArg ModuleCat.Hom.hom ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor R n).map_id X)
    _ = LinearMap.id := rfl

@[simp]
lemma relativeHomologyMap_comp (R : Type u) [CommRing R] {X Y Z : TopPair.{u}} (n : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    relativeHomologyMap R n (f ≫ g) =
      (relativeHomologyMap R n g).comp (relativeHomologyMap R n f) := by
  calc
    _ = (((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor R n).map f) ≫
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor R n).map g).hom :=
      congrArg ModuleCat.Hom.hom ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor R n).map_comp f g)
    _ = _ := rfl

/-- 空间对的泛系数等价关于空间对是自然的。 -/
@[simp]
lemma relativeCohomologyEquivDualHomology_relativeCohomologyMap (R : Type u) [Field R]
    {X Y : TopPair.{u}} (n : ℕ) (f : X ⟶ Y) (α : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R Y n)
    (z : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R X n) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyEquivDualHomology R X n (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n f α) z =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyEquivDualHomology R Y n α (relativeHomologyMap R n f z) :=
  _root_.OAI.Algebra.Homology.LinearDualNaturality.HomologicalComplex.linearDualHomologyEquiv_naturality ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map f) n α z

@[simp]
lemma relativeCohomologyMap_id (R : Type u) [CommRing R] (X : TopPair.{u}) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n (𝟙 X) = LinearMap.id := by
  simp [_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap, _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCochainComplexMap]

@[simp]
lemma relativeCohomologyMap_comp (R : Type u) [CommRing R] {X Y Z : TopPair.{u}} (n : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n (f ≫ g) =
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n f).comp (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n g) := by
  simp [_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap, _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCochainComplexMap,
    HomologicalComplex.homologyMap_comp]

@[reassoc (attr := simp)]
lemma subspaceChainMap_relativeChainProjection (R : Type u) [CommRing R]
    (X : TopPair.{u}) :
    ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom ≫ _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X = 0 :=
  cokernel.condition _

/-- 由子空间的奇异链、环境空间的奇异链及相对奇异链组成的短正合列。 -/
def relativeChainShortComplex (R : Type u) [CommRing R] (X : TopPair.{u}) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom
    (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X)
    (subspaceChainMap_relativeChainProjection R X)

/-- 拓扑空间对中包含映射诱导的奇异链映射是单态射。 -/
lemma relativeChainMap_mono (R : Type u) [CommRing R] (X : TopPair.{u}) :
    Mono ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom := by
  let : Mono X.hom :=
    (TopCat.mono_iff_injective X.hom).mpr X.prop.injective
  change Mono (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R R)).map X.hom)
  apply Functor.map_mono

/-- 拓扑空间对中包含映射诱导的奇异链映射在每个次数上
都是分裂单态射。 -/
lemma relativeChainMap_isSplitMono (R : Type u) [CommRing R] (X : TopPair.{u}) (n : ℕ) :
    IsSplitMono (((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom.f n) :=
  let _ : Mono X.hom := (TopCat.mono_iff_injective X.hom).mpr X.prop.injective
  _root_.OAI.AlgebraicTopology.SimplicialSet.ChainComplexSplit.isSplitMono_singularChainComplexFunctor_map_f X.hom (ModuleCat.of R R) n

/-- 空间对的奇异链构成短正合列。

参见 mathlib 拉取请求 https://github.com/leanprover-community/mathlib4/pull/37659. -/
lemma relativeChainShortComplex_shortExact (R : Type u) [CommRing R] (X : TopPair.{u}) :
    (relativeChainShortComplex R X).ShortExact := by
  let : Mono ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom := relativeChainMap_mono R X
  exact
    { exact := ShortComplex.cokernelSequence_exact ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom
      mono_f := by
        dsimp [relativeChainShortComplex]
        infer_instance
      epi_g := by
        dsimp [relativeChainShortComplex, _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection]
        exact coequalizer.π_epi }

/-- 先忘掉上同调类的相对结构再与绝对同调类配对，等同于
先将同调类投影到相对同调，再在那里配对。 -/
@[simp]
lemma cohomologyEquivDualHomology_relativeCohomologyToAbsolute (R : Type u) [Field R]
    (X : TopPair.{u}) (n : ℕ) (α : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R X n) (z : _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology R X.fst n) :
    cohomologyEquivDualHomology R X.fst n (relativeCohomologyToAbsolute R X n α) z =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyEquivDualHomology R X n α ((relativeHomologyProjection R X n).hom z) :=
  _root_.OAI.Algebra.Homology.LinearDualNaturality.HomologicalComplex.linearDualHomologyEquiv_naturality (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X) n α z

@[simp]
lemma cohomologyEquivDualHomology_forgetSupport (R : Type u) [Field R] (X : TopCat.{u})
    (Z : Set X) (n : ℕ) (α : CohomologyWithSupport R X Z n) (z : _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology R X n) :
    cohomologyEquivDualHomology R X n (forgetSupport R X Z n α) z =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyEquivDualHomology R (TopPair.ofSubset Zᶜ) n α
        ((relativeHomologyProjection R (TopPair.ofSubset Zᶜ) n).hom z) :=
  cohomologyEquivDualHomology_relativeCohomologyToAbsolute R (TopPair.ofSubset Zᶜ) n α z

@[simp]
lemma preimageSupportPairMap_id (X : TopCat.{u}) (Z : Set X) :
    preimageSupportPairMap (𝟙 X) Z = 𝟙 (TopPair.ofSubset Zᶜ) := rfl

@[simp]
lemma cohomologyWithSupportMap_id (R : Type u) [CommRing R] (X : TopCat.{u})
    (Z : Set X) (n : ℕ) :
    cohomologyWithSupportMap R n (𝟙 X) Z = LinearMap.id := by
  unfold cohomologyWithSupportMap
  exact relativeCohomologyMap_id R (TopPair.ofSubset Zᶜ) n

@[simp]
lemma supportInclusionPairMap_rfl (X : TopCat.{u}) (Z : Set X) :
    supportInclusionPairMap X (Set.Subset.rfl : Z ⊆ Z) = 𝟙 (TopPair.ofSubset Zᶜ) := rfl

lemma supportInclusionPairMap_trans (X : TopCat.{u}) {Z W U : Set X}
    (hZW : Z ⊆ W) (hWU : W ⊆ U) :
    supportInclusionPairMap X (hZW.trans hWU) =
      supportInclusionPairMap X hWU ≫ supportInclusionPairMap X hZW := rfl

@[simp]
lemma enlargeSupport_rfl (R : Type u) [CommRing R] (X : TopCat.{u}) (Z : Set X) (n : ℕ) :
    enlargeSupport R X (Set.Subset.rfl : Z ⊆ Z) n = LinearMap.id := by
  rw [enlargeSupport, supportInclusionPairMap_rfl, relativeCohomologyMap_id]

/-- 若相对同调至多含一个元素，则由泛系数等价可知，
相对上同调也至多含一个元素。 -/
lemma relativeCohomology_subsingleton (R : Type u) [Field R] (X : TopPair.{u}) (n : ℕ)
    (h : Subsingleton (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R X n)) :
    Subsingleton (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R X n) :=
  have : Subsingleton (Module.Dual R (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R X n)) :=
    ⟨fun φ ψ => LinearMap.ext fun x => by rw [h.elim x 0, map_zero, map_zero]⟩
  (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyEquivDualHomology R X n).toEquiv.subsingleton

/-- 若相对同调是零对象，则相对上同调也是零对象。 -/
lemma relativeCohomology_isZero (R : Type u) [Field R] (X : TopPair.{u}) (n : ℕ)
    (h : IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R X n)) : IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R X n) :=
  have := relativeCohomology_subsingleton R X n (ModuleCat.subsingleton_of_isZero h)
  ModuleCat.isZero_of_subsingleton _

end
end

end

end OAI.AlgebraicTopology.Singular.CohomologyTo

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
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation -- shake: keep
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.Algebra.Homology.LinearDualNaturality
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits -- shake: keep
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.Category.TopPair

namespace OAI.AlgebraicTopology.Singular.Cohomology

open _root_.AlgebraicTopology

/-!
# 交换环上的奇异上同调

给定拓扑空间 `X` 和交换环 `R`，奇异上链是奇异链的
`R` 线性对偶。其上边界由与奇异边界映射作前复合给出，
其上同调就是以 `R` 为系数的奇异上同调。

对于空间对 `(X,A)`，相对上链是 `C_*(X;R)/C_*(A;R)` 的线性对偶。
取 `A = X \ Z` 即定义了以 `Z` 为支撑的奇异上同调。空间对的映射
在这些上链复形及其上同调上诱导拉回映射。
-/

noncomputable section

open _root_.CategoryTheory Limits

universe u

section
section

/-- 设 `R` 为交换环。这是集中在非负次数上的 `R` 模链复形所成的范畴，
微分使次数降低一，态射为
链映射。 -/
abbrev ChainCategory (R : Type u) [CommRing R] :=
  ChainComplex (ModuleCat.{u} R) ℕ

/-- 设 `R` 为交换环，`X` 为拓扑空间。奇异链复形 `C_*(X;
R)` 以从标准 `n` 单纯形到 `X` 的连续映射为基生成的自由 `R` 模作为
`n` 次项。边界是各个面上的限制的交错和。 -/
abbrev SingularChainComplex (R : Type u) [CommRing R] (X : TopCat.{u}) : ChainCategory R :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj X

/-- `C_[n](X; R)` 是 `X` 上以 `R` 为系数的奇异 `n` 链模。 -/
scoped notation:max "C_[" n "]" "(" Y "; " R ")" =>
  HomologicalComplex.X (SingularChainComplex R Y) n

/-- 设 `R` 为交换环，`X` 为拓扑空间。奇异同调 `H_n(X; R)` 是奇异链复形中
`n` 次循环模去边界所得的模。该复形的链是 `X` 中连续单纯形的
有限 `R` 线性组合。 -/
abbrev Homology (R : Type u) [CommRing R] (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} R :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X

/-- `H_[n](X; R)` 是 `X` 以 `R` 为系数的 `n` 次奇异同调。 -/
scoped notation:max "H_[" n "]" "(" Y "; " R ")" => _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology R Y n

/-- 设 `R` 为交换环，`f : X → Y` 为连续映射。奇异同调上的这个线性映射 `H_n(X; R) →
H_n(Y; R)` 将一个循环的类映到如下所得的类，即将该循环的
每个奇异单纯形都与 `f` 复合后取类。 -/
def homologyMap (R : Type u) [CommRing R] {X Y : TopCat.{u}} (n : ℕ) (f : X ⟶ Y) :
    H_[n](X; R) →ₗ[R] H_[n](Y; R) :=
  (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f).hom

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。这个
函子给出由嵌入诱导的链映射 `C_*(A; R) → C_*(X; R)`。空间对的映射
给出相应的奇异链映射交换方块。 -/
def chainPairFunctor (R : Type u) [CommRing R] :
    TopPair.{u} ⥤ Arrow (ChainCategory R) where
  __ := MorphismProperty.Arrow.forget TopCat.isEmbedding ⊤ ⊤ ⋙
    ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapArrow

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。其
相对奇异链复形为 `C_*(X, A; R) = C_*(X; R)/C_*(A; R)`，微分
由奇异边界诱导。这个函子将空间对的映射映到它在这些
商复形上诱导的映射。 -/
def relativeChainFunctor (R : Type u) [CommRing R] :
    TopPair.{u} ⥤ ChainCategory R :=
  chainPairFunctor R ⋙ Limits.coker (C := ChainCategory R)

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。这个
函子将该空间对映到相对奇异同调 `H_n(X, A; R)`，即商复形
`C_*(X; R)/C_*(A; R)` 中的循环模去边界所得的模，并将空间对的映射映到其诱导的同调映射。 -/
def relativeHomologyFunctor (R : Type u) [CommRing R] (n : ℕ) :
    TopPair.{u} ⥤ ModuleCat.{u} R :=
  relativeChainFunctor R ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。
相对奇异同调 `H_n(X, A; R)` 是商链复形
`C_*(X; R)/C_*(A; R)` 的 `n` 次同调。 -/
abbrev RelativeHomology (R : Type u) [CommRing R] (X : TopPair.{u}) (n : ℕ) :
    ModuleCat.{u} R :=
  (relativeHomologyFunctor R n).obj X

/-- `H_[n](X, A; R)` 是由子集
`A : Set X` 给出的空间对 `(X, A)` 以 `R` 为系数的 `n` 次相对奇异同调。与 Hatcher 书中的记法相同，
空间对中保留逗号，系数写在分号之后。 -/
scoped notation3:max "H_[" n "]" "(" Y ", " A "; " R ")" =>
  RelativeHomology R (TopPair.ofSubset (X := Y) A) n

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。
相对奇异上链构成的模是 `C^n(X, A; R) = Hom_R(C_n(X; R)/C_n(A; R), R)`。等价地，
这些上链是 `X` 上在 `A` 中的单纯形上取零值的上链。其上边界将 `φ` 映到 `φ ∘ ∂`。 -/
abbrev RelativeCochainComplex (R : Type u) [CommRing R] (X : TopPair.{u}) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex ((relativeChainFunctor R).obj X))

/-- `C^n(X, A; R)` 是由子集 `A : Set X` 给出的空间对 `(X, A)`
以 `R` 为系数的相对奇异 `n` 上链模。 -/
scoped notation3:max "C^" n:max "(" Y ", " A "; " R ")" =>
  (RelativeCochainComplex R (TopPair.ofSubset (X := Y) A)).X n

/-- 设 `R` 为交换环，`f : (X, A) → (Y, B)` 为拓扑空间对的映射。这个
拉回 `C^*(Y, B; R) → C^*(X, A; R)` 将相对上链与
`f` 诱导的链映射作前复合。 -/
abbrev relativeCochainComplexMap (R : Type u) [CommRing R] {X Y : TopPair.{u}} (f : X ⟶ Y) :
    RelativeCochainComplex R Y ⟶ RelativeCochainComplex R X :=
  _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((relativeChainFunctor R).map f)

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。
相对奇异上同调 `H^n(X, A; R)` 是复形
`Hom_R(C_*(X; R)/C_*(A; R), R)` 中的上闭链模去上边界所得的模。因此其代表元是 `X` 上
在 `A` 中的单纯形上取零值的奇异上链。 -/
abbrev RelativeCohomology (R : Type u) [CommRing R] (X : TopPair.{u}) (n : ℕ) : ModuleCat.{u} R :=
  (RelativeCochainComplex R X).homology n

/-- `H^n(X, A; R)` 是由子集
`A : Set X` 给出的空间对 `(X, A)` 以 `R` 为系数的 `n` 次相对奇异上同调。 -/
scoped notation3:max "H^" n:max "(" Y ", " A "; " R ")" =>
  RelativeCohomology R (TopPair.ofSubset (X := Y) A) n

/-- 设 `R` 为交换环，`f : (X, A) → (Y, B)` 为拓扑空间对的映射。这个线性
拉回 `H^n(Y, B; R) → H^n(X, A; R)` 将相对上闭链的类映到它与
`f` 诱导的奇异链映射复合所得的类。 -/
def relativeCohomologyMap (R : Type u) [CommRing R] {X Y : TopPair.{u}} (n : ℕ)
    (f : X ⟶ Y) : RelativeCohomology R Y n →ₗ[R] RelativeCohomology R X n :=
  (HomologicalComplex.homologyMap (relativeCochainComplexMap R f) n).hom

/-- 设 `R` 为域，`(X, A)` 为拓扑空间对。在相对循环上对相对奇异上闭链
求值，得到线性等价 `H^n(X, A; R) ≃ Hom_R(H_n(X, A; R), R)`。假设系数环为域
保证了线性对偶的正合性。 -/
def relativeCohomologyEquivDualHomology (R : Type u) [Field R] (X : TopPair.{u}) (n : ℕ) :
    RelativeCohomology R X n ≃ₗ[R] Module.Dual R (RelativeHomology R X n) :=
  (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualHomologyEquiv ((relativeChainFunctor R).obj X)) n

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。这个
商映射 `C_*(X; R) → C_*(X, A; R)` 将每条奇异链映到它模去
`A` 中的链所得的类。 -/
def relativeChainProjection (R : Type u) [CommRing R] (X : TopPair.{u}) :
    SingularChainComplex R X.fst ⟶ (relativeChainFunctor R).obj X :=
  cokernel.π ((chainPairFunctor R).obj X).hom

end
end

end

end OAI.AlgebraicTopology.Singular.Cohomology

/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.NormalProjectionCoclass
import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.MapOfLocalStalks

namespace OAI.AlgebraicTopology.Support.RelativeCohomologySheaf

/-!
# 局部相对上同调预层及其层化

给定支撑 `S ⊆ X`，该预层在 `V` 上的值是空间对
`(V, V \ S)` 的有理系数相对上同调，视为加法群。限制映射是沿
相应空间对的包含映射的拉回，相关的层由此预层层化得到。
本模块还证明了在闭支撑之外的局部消失性。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex
open _root_.TopCat.Presheaf

section
namespace Singular

variable {M : Type} [TopologicalSpace M]

@[simp] theorem neighborhoodSupportInclusionPairMap_id (W S : Set M) :
    _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap (show W ⊆ W from le_refl W) S =
      𝟙 (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W S) := rfl

@[simp] theorem neighborhoodSupportInclusionPairMap_comp {U V W : Set M}
    (hUV : U ⊆ V) (hVW : V ⊆ W) (S : Set M) :
    _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap hUV S ≫ _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap hVW S =
      _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap (hUV.trans hVW) S := rfl

variable (X : TopCat.{0}) (S : Set X) (n : ℕ)

/-- 设 `X` 为拓扑空间，`S ⊆ X` 为子集，`n` 为自然数。此阿贝尔群预层
将每个开集 `V` 送至有理系数相对奇异上同调 `H^n(V, V \ S;
ℚ)`。其中的类由在 `V \ S` 中的单纯形上为零的有理系数奇异上闭链
模去这类上链的上边界得到。限制映射由空间对的包含映射诱导。 -/
def supportRelativeCohomologyPresheaf : TopCat.Presheaf AddCommGrpCat X where
  -- `V ↦ H^n(V, V \ S; ℚ)`.
  obj V := AddCommGrpCat.of (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (V.unop : Set X) S) n)
  map {U V} f := AddCommGrpCat.ofHom
    (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap
      (W := (V.unop : Set X)) (V := (U.unop : Set X)) (leOfHom f.unop) S)).toAddMonoidHom
  map_id V := by
    change AddCommGrpCat.ofHom
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
        (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap (show (V.unop : Set X) ⊆ V.unop from le_refl _) S)).toAddMonoidHom = _
    rw [neighborhoodSupportInclusionPairMap_id, _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeCohomologyMap_id]
    rfl
  map_comp {U V W} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    change _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
      (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap (W := (W.unop : Set X)) (V := (U.unop : Set X))
        (leOfHom (f ≫ g).unop) S) a =
        _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap
          (W := (W.unop : Set X)) (V := (V.unop : Set X)) (leOfHom g.unop) S)
          (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap
            (W := (V.unop : Set X)) (V := (U.unop : Set X)) (leOfHom f.unop) S) a)
    rw [← LinearMap.comp_apply, ← _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeCohomologyMap_comp, neighborhoodSupportInclusionPairMap_comp]

/-- 设 `X` 为拓扑空间，`S ⊆ X` 为子集，`n` 为自然数。层 `𝓗^n_S` 是
`V ↦ H^n(V, V \ S; ℚ)` 的层化，即对开子集上的有理系数相对奇异上同调
作层化。该层的截面在局部由这些相对上同调类表示，
若代表元在更小的邻域上一致，就将它们等同。 -/
def supportRelativeCohomologySheaf : TopCat.Sheaf AddCommGrpCat X :=
  -- 与 `V ↦ H^n(V, V \ S; ℚ)` 伴随的层，记作 `𝓗^n_S`。
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
    (supportRelativeCohomologyPresheaf X S n)

/-- `𝓗_[S]^n(X; ℚ)` 是 `X` 上支撑于 `S` 的第 `n` 个有理系数相对上同调层，
即与 `V ↦ H^n(V, V \ S; ℚ)` 伴随的层。 -/
scoped notation:max "𝓗_[" S "]^" n:max "(" X "; " "ℚ" ")" =>
  supportRelativeCohomologySheaf X S n

/-- 设 `X` 为拓扑空间，`S ⊆ X`，`n` 为自然数。这里给出从预层
`V ↦ H^n(V, V \ S; ℚ)` 到其伴随层 `𝓗^n_S` 的层化映射。它将
开集 `V` 上的相对奇异上同调类送至由该类的各个芽表示的截面。 -/
def supportRelativeCohomologyToSheaf :
    supportRelativeCohomologyPresheaf X S n ⟶ (𝓗_[S]^n(X; ℚ)).obj :=
  toSheafify (Opens.grothendieckTopology X) _

/-- 设 `X` 为拓扑空间，`S ⊆ X`，`V ⊆ X` 为开集，且 `x ∈ V`。给定自然数 `n`，
此映射将 `H^n(V, V \ S; ℚ)` 中的相对奇异上同调类送至它在 `x` 处的芽，
该芽属于预层 `W ↦ H^n(W, W \ S; ℚ)` 层化后在该点的茎。 -/
def supportRelativeCohomologyGerm (V : Opens X) (x : X) (hx : x ∈ V)
    -- `H^n(V, V \ S; ℚ)` 中的一个类。
    (a : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (V : Set X) S) n) :
    (𝓗_[S]^n(X; ℚ)).presheaf.stalk x :=
  (𝓗_[S]^n(X; ℚ)).presheaf.germ V x hx
    ((supportRelativeCohomologyToSheaf X S n).app (op V) a)

end Singular
end

end

end OAI.AlgebraicTopology.Support.RelativeCohomologySheaf

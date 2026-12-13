/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.RelativeCohomologySheaf
import HodgeConjecture.Definitions.AlgebraicTopology.Support.NeighborhoodPairImage
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenSheafification

namespace OAI.AlgebraicTopology.Support.RelativeCohomologyOpenTransport

open scoped OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular

/-!
# 沿开嵌入转移相对上同调层

嵌入所给的同胚将邻域与支撑构成的空间对同其像等同，
且这些等同与空间对的包含映射可交换，从而给出预层同构。
随后通过层化转移归一化截面，并明确给出层化单位
所对应的交换方块。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace _root_.Topology Opposite

section
namespace Singular

variable {X Y : TopCat.{0}} (f : Y ⟶ X) (hf : IsOpenEmbedding f)
  (S : Set X) (B : Set Y) (hB : f ⁻¹' S = B)

/-- 空间对与其像之间的等同保持邻域的包含关系。 -/
theorem neighborhoodSupportPairImageIso_naturality {U V : Opens Y} (hUV : U ≤ V) :
    _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap (W := (U : Set Y)) (V := (V : Set Y)) hUV B ≫
      (_root_.OAI.AlgebraicTopology.Support.NeighborhoodPairImage.Singular.neighborhoodSupportPairImageIso f hf.isEmbedding (V : Set Y) B S
        (fun y _ => by rw [← hB]; rfl)).hom =
    (_root_.OAI.AlgebraicTopology.Support.NeighborhoodPairImage.Singular.neighborhoodSupportPairImageIso f hf.isEmbedding (U : Set Y) B S
      (fun y _ => by rw [← hB]; rfl)).hom ≫
      _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap
        (W := (hf.functor.obj U : Set X)) (V := (hf.functor.obj V : Set X))
        (Set.image_mono hUV) S := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 设 `f : Y → X` 为拓扑空间的开嵌入，`S ⊆ X`，并令 `B = f⁻¹(S)`。
给定自然数 `n`，拉回将 `Y` 上由 `V ↦ H^n(f(V), f(V)
\ S; ℚ)` 和 `V ↦ H^n(V, V \ B; ℚ)` 给出的两个预层等同。这些群是相对奇异上同调群，
其限制映射由包含映射诱导。 -/
def supportRelativeCohomologyPresheafOpenIso (n : ℕ) :
    hf.functor.op ⋙ _root_.OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular.supportRelativeCohomologyPresheaf X S n ≅
      _root_.OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular.supportRelativeCohomologyPresheaf Y B n :=
  NatIso.ofComponents (fun V =>
    (_root_.OAI.AlgebraicTopology.Support.NeighborhoodPairImage.Singular.neighborhoodSupportPairImageCohomologyEquiv f hf.isEmbedding (V.unop : Set Y) B S
      (fun y _ => by rw [← hB]; rfl) n).toAddEquiv.toAddCommGrpIso) (by
    intro U V g
    apply AddCommGrpCat.hom_ext
    ext a
    change _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
        (_root_.OAI.AlgebraicTopology.Support.NeighborhoodPairImage.Singular.neighborhoodSupportPairImageIso f hf.isEmbedding (V.unop : Set Y) B S
          (fun y _ => by rw [← hB]; rfl)).hom
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
          (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap (Set.image_mono (leOfHom g.unop)) S) a) =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
        (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap (W := (V.unop : Set Y))
          (V := (U.unop : Set Y)) (leOfHom g.unop) B)
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ n
          (_root_.OAI.AlgebraicTopology.Support.NeighborhoodPairImage.Singular.neighborhoodSupportPairImageIso f hf.isEmbedding (U.unop : Set Y) B S
            (fun y _ => by rw [← hB]; rfl)).hom a)
    rw [← LinearMap.comp_apply, ← _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeCohomologyMap_comp,
      ← neighborhoodSupportPairImageIso_naturality f hf S B hB (leOfHom g.unop),
      _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeCohomologyMap_comp]
    rfl)

/-- 设 `f : Y → X` 为拓扑空间的开嵌入，`P` 为 `X` 上的阿贝尔群预层。
将预层 `V ↦ P(f(V))` 层化与沿 `f` 限制 `P` 的层化，在 `Y` 上得到同构的层。
这里给出由层化单位诱导的该同构。 -/
def supportOpenEmbeddingSheafificationIso (P : TopCat.Presheaf AddCommGrpCat X) :
    (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj (hf.functor.op ⋙ P) ≅
      (hf.sheafPullback AddCommGrpCat).obj
        ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj P) :=
  letI : hf.functor.IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
    hf.functor_isContinuous
  letI : hf.functor.IsCocontinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenSheafification.Topology.IsOpenEmbedding.functor_isCocontinuous hf)
  (hf.functor.pushforwardContinuousSheafificationCompatibility AddCommGrpCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).app P

/-- 设 `f : Y → X` 为拓扑空间的开嵌入，`S ⊆ X`，并令 `B = f⁻¹(S)`。
用 `𝓗^n_S` 表示 `V ↦ H^n(V, V \ S; ℚ)` 的层化，并以同样方式在 `Y` 上
定义 `𝓗^n_B`。相对奇异上同调的拉回给出层同构 `𝓗^n_B ≅
f⁻¹𝓗^n_S`。 -/
def supportRelativeCohomologySheafOpenIso (n : ℕ) :
    -- `Y` 上的 `𝓗^n_B` 是沿开嵌入 `f` 对 `𝓗^n_S` 所作的限制。
    𝓗_[B]^n(Y; ℚ) ≅
      -- 沿 `f` 限制层。
      (hf.sheafPullback AddCommGrpCat).obj 𝓗_[S]^n(X; ℚ) :=
  (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).mapIso
      (supportRelativeCohomologyPresheafOpenIso f hf S B hB n).symm ≪≫
    supportOpenEmbeddingSheafificationIso f hf (_root_.OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular.supportRelativeCohomologyPresheaf X S n)

/-- 设 `f : Y → X` 为拓扑空间的开嵌入，`S ⊆ X`，并令 `B = f⁻¹(S)`。
用 `𝓗^n_S` 表示 `V ↦ H^n(V, V \ S; ℚ)` 的层化，并以同样方式在 `Y` 上
定义 `𝓗^n_B`。这里利用 `f` 诱导的空间对之间的同胚，将 `𝓗^n_B` 的整体截面
送至 `𝓗^n_S` 在开像 `f(Y)` 上的截面。 -/
def supportRelativeCohomologySectionOpenImage (n : ℕ)
    -- `𝓗^n_B` 在 `Y` 上的一个整体截面。
    (s : (𝓗_[B]^n(Y; ℚ)).presheaf.obj (op ⊤)) :
    -- `𝓗^n_S` 在开集 `f(Y) ⊆ X` 上的一个截面。
    (𝓗_[S]^n(X; ℚ)).presheaf.obj
      -- 开集 `f(Y)`。
      (op (hf.functor.obj ⊤)) :=
  (supportRelativeCohomologySheafOpenIso f hf S B hB n).hom.hom.app (op ⊤) s

/-- 设 `f : Y → X` 为拓扑空间的开嵌入，`S ⊆ X`，并令 `B = f⁻¹(S)`。
用 `𝓗^n_S` 表示 `V ↦ H^n(V, V \ S; ℚ)` 的层化，并以同样方式在 `Y` 上
定义 `𝓗^n_B`。对于给定的开集 `U = f(Y)`，这里利用 `f` 诱导的同胚和已知的
开集等式，将 `𝓗^n_B` 的整体截面送至 `𝓗^n_S` 在 `U` 上的截面。 -/
def supportRelativeCohomologySectionOnOpen (n : ℕ) (U : Opens X)
    (hU : hf.functor.obj ⊤ = U)
    (s : (𝓗_[B]^n(Y; ℚ)).presheaf.obj (op ⊤)) :
    (𝓗_[S]^n(X; ℚ)).presheaf.obj (op U) :=
  (𝓗_[S]^n(X; ℚ)).presheaf.map (eqToHom hU.symm).op
    (supportRelativeCohomologySectionOpenImage f hf S B hB n s)

end Singular
end

end

end OAI.AlgebraicTopology.Support.RelativeCohomologyOpenTransport

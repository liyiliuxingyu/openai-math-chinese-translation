/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FlattenedSupport
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.CenteredComplexOrientation
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.Purity

namespace OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass

/-!
# 法向投影与局部带支撑上同调类

将支撑集展平的坐标卡的法向投影在其定义域的每个开子集上都给出一个
空间对映射，沿此映射拉回给定的法向上同调类与限制相容。
下文的径向纤维分解表明，该上同调类就是归一化的局部上同调类。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

section
namespace Singular

variable {M : Type} [TopologicalSpace M]

/-- 设 `M` 为拓扑空间，`W ⊆ V` 和 `S` 是 `M` 的子集。这里给出空间对映射 `(W,
W \ S) → (V, V \ S)`，两个分量都是相应子空间的包含映射。 -/
def neighborhoodSupportInclusionPairMap {W V : Set M} (hWV : W ⊆ V) (S : Set M) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W S ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair V S :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun w => ⟨w.1, hWV w.2⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun w => ⟨⟨w.1.1, hWV w.1.2⟩, w.2⟩, by fun_prop⟩) (by ext w; rfl)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)
  (e : OpenPartialHomeomorph M (E × (Fin c → ℂ))) (S : Set M)
  (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)

/-- 设 `M` 为拓扑空间，`E` 为实赋范向量空间，`e` 为从
`M` 的某个开子集到 `E × ℂ^c` 的坐标卡。设 `S ⊆ M` 在该坐标卡中恰好对应于第二个
坐标的零点集。对坐标卡定义域内的 `W`，法向投影 `w ↦ (e(w)).2` 给出空间对
映射 `(W, W \ S) → (ℂ^c, ℂ^c \ {0})`。 -/
def chartNormalProjectionPair (W : Set M) (hW : W ⊆ e.source) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W S ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ c :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun w => (e w.1).2, ((e.continuousOn.mono hW).domRestrict).snd⟩)
    (TopCat.ofHom ⟨fun w => ⟨(e w.1.1).2, fun h => w.2 ((hS _ (hW w.1.2)).mpr h)⟩,
      ((((e.continuousOn.mono hW).domRestrict).comp continuous_subtype_val).snd).subtype_mk _⟩)
    (by ext w; rfl)

/-- 设 `M` 为拓扑空间，配有取值于 `E × ℂ^c` 的坐标图 `e`，其中 `E` 是实赋范
向量空间。设 `S ⊆ M` 是该坐标图中法向坐标为零的点集。对图定义域内的 `W`，
`H^{2c}(W, W \ S; ℚ)` 中的这个类是沿法向投影拉回某个类所得，
后者在 `(ℂ^c, ℂ^c \ {0})` 的复定向类上的取值为 `1`。 -/
def chartNormalProjectionCoclass (W : Set M) (hW : W ⊆ e.source) :
    -- 将 `H^{2c}(ℂ^c, ℂ^c \ {0}; ℚ)` 中的归一化类拉回到 `H^{2c}(W, W \ S; ℚ)` 所得的类。
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W S) (2 * c) :=
  _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap ℚ (2 * c) (chartNormalProjectionPair E c e S hS W hW)
    (_root_.OAI.AlgebraicGeometry.Cycle.LocalPurity.AlgebraicTopology.Singular.normalizedRelativeCoclass (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c)
      (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator.Singular.standardComplexLocalClass_ne_zero_for_chart c))

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass

/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.SmoothPair.CoclassSection
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.SmoothSupportPurity
import HodgeConjecture.Definitions.AlgebraicTopology.Support.RelativeCohomologyOpenTransport

namespace OAI.AlgebraicGeometry.Cycle.SmoothSupportCoclassSection

open scoped OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular

open _root_.AlgebraicGeometry

/-!
# 原环境空间中支撑光滑的开集上的归一化分支上同调类

分支的光滑点集在其奇异边界的补集中是闭的。在该补集上，
以光滑点集为支撑并按指定方式精确归一化的截面经解析开嵌入传递，
得到原环境空间的相对上同调层在奇异边界的补集
上的一个截面。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace _root_.Topology Opposite
open _root_.OAI.AlgebraicTopology.Singular

section
namespace ComplexPoint

section Component

variable (X : Over (Spec ↧ℂ))
  [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left)
  {p : ℕ} (hx : Order.coheight x = p)

include hx in
/-- 将光滑点集视为 `Spec ℂ` 上的概形时的维数。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension :
    SmoothOfRelativeDimension (_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - p) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver X x).hom :=
  _root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothCoe.cycleComponentSmoothLocus_smoothOfRelativeDimension X x hx

include X hx in
omit [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] in
/-- 由余高度界推出的余维计算。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLift_codimension :
    _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - (_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - p) = p := by
  have h := _root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.SmoothOfRelativeDimension.coheight_le_complex (f := X.hom) (d := _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left) x
  rw [hx] at h
  have hpd : p ≤ _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left := by exact_mod_cast h
  omega

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为余维为 `p`、
泛点为 `x` 的整子簇。在开概形 `X \
Z_sing` 的解析空间上，考虑将 `V ↦ H^{2p}(V, V \ Z_reg(ℂ); ℚ)` 层化所得的层。这里给出其整体截面，
它通过粘合局部法向定向上同调类而得。局部类经过归一化，与复法空间
的定向类配对所得的值为 `1`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftCoclassSection :
    -- 支撑为 `Z_reg` 的像。若所考虑的代数簇为 `Z ⊆ X`，则环境空间是
    -- 视为复流形的开集 `X \ Z_sing`。
    (𝓗_[Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusClosedLiftOver X x))]^(2 * p)
      (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusAmbientOpenOver X x)); ℚ)).presheaf.obj
      (op ⊤) :=
  letI := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  have hdeg := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLift_codimension X x hx
  hdeg ▸ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSection
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusAmbientOpenOver X x)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver X x)
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusClosedLiftOver X x) (_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - p) (_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left)

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`x` 为概形点，`Z` 为其
在 `X` 中的约化闭包。这里给出由开子概形的包含映射诱导的连续映射 `(X \ Z_sing)(ℂ) → X(ℂ)`。
它将定义域与解析开集 `X(ℂ) \
Z_sing(ℂ)` 等同起来。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap :
    TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusAmbientOpenOver X x)) ⟶
    TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :=
  TopCat.ofHom (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.continuousMap
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusAmbientOpen X x)))

omit [IsIntegral X.left] [Smooth X.hom] in
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding :
    IsOpenEmbedding (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap X x) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isOpenEmbedding_map_open X (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusAmbientOpen X x)

/-- 由提升的像定理可传递属于支撑这一条件。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap_support :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap X x ⁻¹' _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentSupport X x =
      Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusClosedLiftOver X x)) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusClosedLift_complexPoints_range X x).symm

omit [IsIntegral X.left] [Smooth X.hom] in
/-- 像开集恰为第一层典范奇异边界的补集。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap_imageOpen :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x).functor.obj ⊤ =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothSupportAmbientOpen X x := by
  apply Opens.ext
  change (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap X x) '' Set.univ = _
  rw [Set.image_univ]
  exact _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusAmbientOpen_analytic_image X x

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为余维为 `p`、
泛点为 `x` 的整子簇。记 `S = Z(ℂ)`、`U = X(ℂ) \ Z_sing(ℂ)`，并将
`V ↦ H^{2p}(V, V \ S; ℚ)` 的层化记作 `𝓗^{2p}_S`。这里给出 `𝓗^{2p}_S` 在
`U` 上的截面，它由沿 `Z_reg(ℂ)` 借助复法坐标定义的
局部上同调类粘合而成。局部类经过归一化，使其与复法空间的定向类
配对所得的值为 `1`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothSupportCoclassSection :
    -- 支撑为 `Z(ℂ)`，即 `X(ℂ)` 中属于该子簇的复点所成的集合。
    (𝓗_[_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentSupport X x]^(2 * p)(TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); ℚ)).presheaf.obj
      -- 奇异边界的补集所对应的复点开集，即 `X(ℂ) \ Z_sing(ℂ)`。
      (op (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothSupportAmbientOpen X x)) :=
  _root_.OAI.AlgebraicTopology.Support.RelativeCohomologyOpenTransport.Singular.supportRelativeCohomologySectionOnOpen (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap X x)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x)
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentSupport X x)
    (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift.cycleComponentSmoothLocusClosedLiftOver X x)))
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap_support X x)
    (2 * p) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothSupportAmbientOpen X x)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftAmbientMap_imageOpen X x)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothClosedLiftCoclassSection X x hx)

end Component

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.SmoothSupportCoclassSection

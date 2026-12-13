/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Component.SingularClosedFiltration

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.Cycle.ComponentSingularGe

open _root_.AlgebraicGeometry

/-!
# 奇异分支局部化归纳所用的环境空间中的闭支撑

以下引理涉及下列模块中的定义
`HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Component.SingularClosedFiltration`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable (X : Over (Spec ↧ℂ))
  [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left)

/-- 设 `X` 为光滑整复射影概形，`Z` 为 `x ∈ X` 的约化闭包。
令 `S₀ = Z_sing`、`S_{k+1} = (S_k)_sing`，并赋予每个闭子集约化概形
结构。这里给出定义该滤过的有限列表的长度，从这一指标
开始各项均为空集。 -/
abbrev cycleComponentSingularFiltrationLength : ℕ :=
  (_root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.cycleComponentSingularStratification X x).length

/-- 设 `X` 为光滑整复射影概形，`Z` 为 `x ∈ X` 的约化闭包。
令 `S₀ = Z_sing`、`S_{k+1} = (S_k)_sing`，并赋予每个闭子集约化概形
结构。这里的光滑概形是带有诱导约化结构的分层 `S_k \ S_{k+1}`。 -/
abbrev cycleComponentSingularFiltrationStratum (k : ℕ) : Scheme :=
  _root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPiece (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularClosedFiltration X x k)

/-- 设 `X` 为光滑整复射影概形，`Z` 为 `x ∈ X` 的约化闭包。
令 `S₀ = Z_sing`、`S_{k+1} = (S_k)_sing`，并赋予每个闭子集约化概形
结构。此态射为光滑分层 `S_k \ S_{k+1}` 到 `X` 的包含映射。 -/
def cycleComponentSingularFiltrationStratumι (k : ℕ) :
    cycleComponentSingularFiltrationStratum X x k ⟶ X.left :=
  _root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPieceι (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularClosedFiltration X x k) ≫ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x

/-- 奇异滤过中的一个分层及其到 `Spec ℂ` 的诱导结构态射。 -/
abbrev cycleComponentSingularFiltrationStratumOver (k : ℕ) : Over (Spec ↧ℂ) :=
  Over.mk (cycleComponentSingularFiltrationStratumι X x k ≫ X.hom)

/-- 将分层的浸入封装为 `Spec ℂ` 上的态射。 -/
def cycleComponentSingularFiltrationStratumOverι (k : ℕ) :
    cycleComponentSingularFiltrationStratumOver X x k ⟶ X :=
  Over.homMk (cycleComponentSingularFiltrationStratumι X x k) rfl

instance cycleComponentSingularFiltrationStratumOverι_isImmersion (k : ℕ) :
    IsImmersion (cycleComponentSingularFiltrationStratumOverι X x k).left := by
  change IsImmersion (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPieceι (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularClosedFiltration X x k) ≫ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
instance cycleComponentSingularFiltrationStratumι_isImmersion (k : ℕ) :
    IsImmersion (cycleComponentSingularFiltrationStratumι X x k) := by
  dsimp [cycleComponentSingularFiltrationStratumι]
  infer_instance

instance cycleComponentSingularFiltrationStratum_smooth (k : ℕ) :
    Smooth (cycleComponentSingularFiltrationStratumι X x k ≫ X.hom) := by
  change Smooth ((_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPieceι (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularClosedFiltration X x k) ≫ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) ≫ X.hom)
  rw [Category.assoc]
  infer_instance

instance cycleComponentSingularFiltrationStratumOver_locallyOfFiniteType (k : ℕ) :
    LocallyOfFiniteType (cycleComponentSingularFiltrationStratumOver X x k).hom := by
  change LocallyOfFiniteType (cycleComponentSingularFiltrationStratumι X x k ≫ X.hom)
  infer_instance

omit [IsIntegral X.left] [Smooth X.hom] in
/-- 环境空间中相邻两级之差恰为光滑分层的像。 -/
theorem cycleComponentSingularAmbientClosedFiltration_layer (k : ℕ) :
    Set.range (cycleComponentSingularFiltrationStratumι X x k) =
      (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x k : Set X.left) \
        (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x (k + 1) : Set X.left) := by
  rw [cycleComponentSingularFiltrationStratumι, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, _root_.OAI.AlgebraicGeometry.Stratification.ClosedFiltration.reducedSmoothClosedFiltration_layer]
  exact Set.image_sdiff (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x).isClosedEmbedding.injective _ _

/-- 设 `X` 为光滑整复射影概形，`Z` 为 `x ∈ X` 的约化闭包。
令 `S₀ = Z_sing`、`S_{k+1} = (S_k)_sing`，并赋予每个闭子集约化概形
结构。此开子概形为 `X \ S_{k+1}`，第 `k` 个分层在其中是闭的。 -/
def cycleComponentSingularStratumAmbientOpen (k : ℕ) : X.left.Opens :=
  (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x (k + 1)).compl

/-- 设 `X` 为光滑整复射影概形，`Z` 为 `x ∈ X` 的约化闭包。
令 `S₀ = Z_sing`、`S_{k+1} = (S_k)_sing`，并赋予每个闭子集约化概形
结构。这里给出光滑分层 `S_k \ S_{k+1}` 到开子概形
`X \ S_{k+1}` 的包含映射。 -/
def cycleComponentSingularStratumClosedLift (k : ℕ) :
    cycleComponentSingularFiltrationStratum X x k ⟶
      cycleComponentSingularStratumAmbientOpen X x k :=
  IsOpenImmersion.lift (cycleComponentSingularStratumAmbientOpen X x k).ι
    (cycleComponentSingularFiltrationStratumι X x k) (by
      rw [Scheme.Opens.range_ι]
      intro y hy
      exact ((cycleComponentSingularAmbientClosedFiltration_layer X x k).le hy).2)

/-- 用于局部化的开集及其到 `Spec ℂ` 的诱导结构态射。 -/
abbrev cycleComponentSingularStratumAmbientOpenOver (k : ℕ) : Over (Spec ↧ℂ) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X (cycleComponentSingularStratumAmbientOpen X x k)

instance cycleComponentSingularStratumAmbientOpenOver_locallyOfFiniteType (k : ℕ) :
    LocallyOfFiniteType (cycleComponentSingularStratumAmbientOpenOver X x k).hom := by
  change LocallyOfFiniteType
    ((cycleComponentSingularStratumAmbientOpen X x k).ι ≫ X.hom)
  infer_instance

omit [IsIntegral X.left] [Smooth X.hom] in
@[reassoc (attr := simp)]
theorem cycleComponentSingularStratumClosedLift_ι (k : ℕ) :
    cycleComponentSingularStratumClosedLift X x k ≫
      (cycleComponentSingularStratumAmbientOpen X x k).ι =
        cycleComponentSingularFiltrationStratumι X x k :=
  IsOpenImmersion.lift_fac _ _ _

/-- 将分层的闭提升封装为 `Spec ℂ` 上的态射。 -/
def cycleComponentSingularStratumClosedLiftOver (k : ℕ) :
    cycleComponentSingularFiltrationStratumOver X x k ⟶
      cycleComponentSingularStratumAmbientOpenOver X x k :=
  Over.homMk (cycleComponentSingularStratumClosedLift X x k) (by
    change cycleComponentSingularStratumClosedLift X x k ≫
      ((cycleComponentSingularStratumAmbientOpen X x k).ι ≫ X.hom) =
        cycleComponentSingularFiltrationStratumι X x k ≫ X.hom
    rw [← Category.assoc, cycleComponentSingularStratumClosedLift_ι])

omit [IsIntegral X.left] [Smooth X.hom] in
/-- 它的闭像恰为当前支撑在该开集上的限制。 -/
theorem range_cycleComponentSingularStratumClosedLift (k : ℕ) :
    Set.range (cycleComponentSingularStratumClosedLift X x k) =
      (cycleComponentSingularStratumAmbientOpen X x k).ι ⁻¹'
        (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x k : Set X.left) := by
  have hf (w : cycleComponentSingularFiltrationStratum X x k) :
      (cycleComponentSingularStratumAmbientOpen X x k).ι
        (cycleComponentSingularStratumClosedLift X x k w) =
          cycleComponentSingularFiltrationStratumι X x k w :=
    congrArg (fun f => f w) (cycleComponentSingularStratumClosedLift_ι X x k)
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ((cycleComponentSingularAmbientClosedFiltration_layer X x k).le ⟨w, (hf w).symm⟩).1
  · intro hy
    obtain ⟨w, hw⟩ := (cycleComponentSingularAmbientClosedFiltration_layer X x k).ge ⟨hy, y.2⟩
    exact ⟨w, (cycleComponentSingularStratumAmbientOpen X x k).ι.isOpenEmbedding.injective
      ((hf w).trans hw)⟩

/-- 每个分层都闭浸入局部化所需的相应开集。 -/
instance cycleComponentSingularStratumClosedLift_isClosedImmersion (k : ℕ) :
    IsClosedImmersion (cycleComponentSingularStratumClosedLift X x k) := by
  have : IsPreimmersion (cycleComponentSingularStratumClosedLift X x k ≫
      (cycleComponentSingularStratumAmbientOpen X x k).ι) := by
    rw [cycleComponentSingularStratumClosedLift_ι]
    infer_instance
  let : IsPreimmersion (cycleComponentSingularStratumClosedLift X x k) :=
    .of_comp (cycleComponentSingularStratumClosedLift X x k)
      (cycleComponentSingularStratumAmbientOpen X x k).ι
  apply IsClosedImmersion.of_isPreimmersion
  rw [range_cycleComponentSingularStratumClosedLift]
  exact (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x k).isClosed.preimage
    (cycleComponentSingularStratumAmbientOpen X x k).ι.continuous

instance cycleComponentSingularStratumClosedLiftOver_isClosedImmersion (k : ℕ) :
    IsClosedImmersion (cycleComponentSingularStratumClosedLiftOver X x k).left := by
  change IsClosedImmersion (cycleComponentSingularStratumClosedLift X x k)
  infer_instance

/-- 用于局部化的开集仍然光滑，且维数与原环境空间相同。 -/
instance cycleComponentSingularStratumAmbientOpen_smoothOfRelativeDimension
    (k d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    SmoothOfRelativeDimension d ((cycleComponentSingularStratumAmbientOpen X x k).ι ≫ X.hom) := by
  simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 d
    (cycleComponentSingularStratumAmbientOpen X x k).ι X.hom

instance cycleComponentSingularStratumClosedLift_smooth (k : ℕ) :
    Smooth (cycleComponentSingularStratumClosedLift X x k ≫
      (cycleComponentSingularStratumAmbientOpen X x k).ι ≫ X.hom) := by
  rw [← Category.assoc, cycleComponentSingularStratumClosedLift_ι]
  infer_instance

namespace ComplexPoint

/-- 将光滑点集到环境代数簇的浸入封装为 `Spec ℂ` 上的态射。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOverι : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver X x ⟶ X :=
  Over.homMk ((_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.ι ≫
    _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) rfl

instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOverι_isImmersion :
    IsImmersion (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOverι X x).left := by
  change IsImmersion ((_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.ι ≫
    _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x)
  infer_instance

end ComplexPoint
end

end

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable (X : Over (Spec ↧ℂ))
  [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left)

theorem cycleComponentSingularClosedFiltration_length :
    _root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularClosedFiltration X x
      (_root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.cycleComponentSingularStratification X x).length = ⊥ := by
  let := _root_.OAI.AlgebraicGeometry.Cycle.SupportEq.cycleComponent_isNoetherian X x
  exact _root_.OAI.AlgebraicGeometry.Stratification.ClosedFiltration.reducedSmoothClosedFiltration_length _ _

omit [IsIntegral X.left] [Smooth X.hom] in
theorem cycleComponentSingularAmbientClosedFiltration_antitone :
    Antitone (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x) :=
  fun _ _ hkl ↦ Set.image_mono (_root_.OAI.AlgebraicGeometry.Stratification.ClosedFiltration.reducedSmoothClosedFiltration_antitone _ _ hkl)

theorem cycleComponentSingularAmbientClosedFiltration_length :
    _root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x
      (_root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.cycleComponentSingularStratification X x).length = ⊥ := by
  apply SetLike.coe_injective
  change _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ''
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularClosedFiltration X x
      (_root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.cycleComponentSingularStratification X x).length : Set _) = ∅
  rw [cycleComponentSingularClosedFiltration_length]
  exact Set.image_empty _

/-- 每一步剩下的闭集的维数均不超过奇异边界的维数上界。 -/
theorem cycleComponentSingularClosedFiltration_dimension_lt
    {p : ℕ} (hx : Order.coheight x = p) (k : ℕ) :
    topologicalKrullDim (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularClosedFiltration X x k) < (_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - p : ℕ) :=
  (IsEmbedding.inclusion (_root_.OAI.AlgebraicGeometry.Stratification.ClosedFiltration.reducedSmoothClosedFiltration_le _ _ k)).isInducing.topologicalKrullDim_le.trans_lt
    (_root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.topologicalKrullDim_cycleComponent_singularLocus_lt X x hx)

/-- 每个光滑分层的维数都严格小于该分支的维数。 -/
theorem cycleComponentSingularFiltrationStratum_dimension_lt
    {p : ℕ} (hx : Order.coheight x = p) (k : ℕ) :
    topologicalKrullDim (cycleComponentSingularFiltrationStratum X x k) < (_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - p : ℕ) :=
  (_root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.topologicalKrullDim_reducedClosedSmoothPiece_le _ le_rfl).trans_lt
    (cycleComponentSingularClosedFiltration_dimension_lt X x hx k)

/-- 法余维下界在每个分层的各点的标准光滑仿射邻域上
均成立，分层的维数不恒定时也不例外。 -/
theorem cycleComponentSingularFiltrationStratum_exists_affine_normalCodimension_ge
    {p : ℕ} (hx : Order.coheight x = p) (k : ℕ)
    (z : cycleComponentSingularFiltrationStratum X x k) :
    ∃ (U : (cycleComponentSingularFiltrationStratum X x k).Opens) (_ : IsAffineOpen U),
      z ∈ U ∧ ∃ n : ℕ, n < _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - p ∧ p + 1 ≤ _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - n ∧
        RingHom.IsStandardSmoothOfRelativeDimension n
          ((cycleComponentSingularFiltrationStratumι X x k ≫ X.hom).appLE ⊤ U (by simp)).hom := by
  obtain ⟨U, hU, hzU, n, hn, hstd⟩ :=
    _root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.exists_affine_relativeDimension_lt_of_topologicalKrullDim_lt
      (cycleComponentSingularFiltrationStratumι X x k ≫ X.hom)
      (cycleComponentSingularFiltrationStratum_dimension_lt X x hx k) z
  exact ⟨U, hU, hzU, n, hn, by omega, hstd⟩

/-- 由维数界可得局部维数固定的光滑概形态射，
可直接用于构造法坐标。 -/
theorem cycleComponentSingularFiltrationStratum_exists_smooth_relativeDimension
    {p : ℕ} (hx : Order.coheight x = p) (k : ℕ)
    (z : cycleComponentSingularFiltrationStratum X x k) :
    ∃ (U : (cycleComponentSingularFiltrationStratum X x k).Opens) (_ : IsAffineOpen U),
      z ∈ U ∧ ∃ n : ℕ, n < _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - p ∧ p + 1 ≤ _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left - n ∧
        SmoothOfRelativeDimension n (U.ι ≫ cycleComponentSingularFiltrationStratumι X x k ≫ X.hom) := by
  obtain ⟨U, hU, hzU, n, hn, hcodim, hstd⟩ :=
    cycleComponentSingularFiltrationStratum_exists_affine_normalCodimension_ge X x
      hx k z
  exact ⟨U, hU, hzU, n, hn, hcodim,
    _root_.OAI.AlgebraicGeometry.Smooth.AffineRelativeDimension.smoothOfRelativeDimension_affineOpen_of_isStandardSmooth _ hU hstd⟩

namespace ComplexPoint

omit [IsIntegral X.left] [Smooth X.hom] in
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration_antitone :
    Antitone (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration X x) :=
  fun _ _ hkl _ hz ↦ _root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularAmbientClosedFiltration_antitone X x hkl hz

theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration_length :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration X x
      (_root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.cycleComponentSingularStratification X x).length = ⊥ := by
  apply SetLike.coe_injective
  change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying ⁻¹'
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x
      (_root_.OAI.AlgebraicGeometry.Smooth.SingularLocusDimension.cycleComponentSingularStratification X x).length : Set X.left) = ∅
  rw [_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularAmbientClosedFiltration_length]
  exact Set.preimage_empty

omit [IsIntegral X.left] [Smooth X.hom] in
/-- 解析空间中相邻两级之差均为相应光滑分层的复点集的像。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration_layer (k : ℕ) :
    Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularFiltrationStratumOverι X x k)) =
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration X x k : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) \
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration X x (k + 1) : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.range_map_of_isImmersion X]
  change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying ⁻¹' Set.range (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularFiltrationStratumι X x k) = _
  rw [_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularAmbientClosedFiltration_layer]
  rfl

omit [IsIntegral X.left] [Smooth X.hom] in
/-- 在用于局部化的开集中，分层经闭嵌入所得的像就是当前解析
闭支撑在该开集上的限制。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularStratumClosedLift_complexPoints_range (k : ℕ) :
    Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularStratumClosedLiftOver X x k)) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularStratumAmbientOpen X x k)) ⁻¹'
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration X x k : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.range_map_of_isImmersion]
  change (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularStratumAmbientOpenOver X x k) →
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularStratumAmbientOpenOver X x k).left) ⁻¹'
      Set.range (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.cycleComponentSingularStratumClosedLift X x k) = _
  rw [_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularGe.range_cycleComponentSingularStratumClosedLift]
  rfl

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.ComponentSingularGe

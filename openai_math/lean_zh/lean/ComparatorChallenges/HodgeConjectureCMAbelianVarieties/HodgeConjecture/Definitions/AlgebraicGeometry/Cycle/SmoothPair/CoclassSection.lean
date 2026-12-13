/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.SmoothPair.CoclassOverlap
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.RelativeCohomologySheaf

namespace OAI.AlgebraicGeometry.Cycle.SmoothPairCoclassSection

open scoped OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular

open _root_.AlgebraicGeometry

/-!
# 光滑支撑集上归一化上同调类的整体截面

全纯法向坐标卡给出局部相对上同调类。这些类在环境空间的重叠区域上一致，
因而它们在层中的芽相同。在闭像之外，相对复形为零，
所以这些芽也为零。于是由层的唯一粘合性质得到
满足复定向归一化条件的整体截面。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite
open _root_.OAI.AlgebraicTopology.Singular
open _root_.TopCat.Presheaf

section
namespace ComplexPoint

variable (X Y : Over (Spec ↧ℂ))
  (i : Y ⟶ X) (m d : ℕ)
  [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
  [IsClosedImmersion i.left]

/-- 设 `i : Y → X` 是维数分别为 `m` 和
`d` 的光滑复概形之间的闭浸入，令 `S = i(Y(ℂ))`，`c = d-m`。对于 `z ∈ Y(ℂ)`，
这里给出在 `i(z)` 附近选定的全纯坐标卡的定义域，坐标取值于 `ℂ^m × ℂ^c`，
且 `S` 是法向坐标的零点集。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y) :
    Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :=
  ⟨(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionHolomorphicFlatteningChart X Y i m d z).source,
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionHolomorphicFlatteningChart X Y i m d z).open_source⟩

theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.mem_smoothClosedSupportChartOpen (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionHolomorphicFlatteningChart_mem_source X Y i m d z

/-- 设 `i : Y → X` 是维数分别为 `m,d` 的光滑复概形之间的闭浸入。令 `S =
i(Y(ℂ))`，`c = d-m`。这里给出 `X(ℂ)` 上的相对奇异上同调预层
`V ↦ H^{2c}(V,V \ S;ℚ)` 视为阿贝尔群预层后的层化。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSheaf : TopCat.Sheaf AddCommGrpCat
    (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) :=
  -- 支撑集为 `Y(ℂ) ⊆ X(ℂ)`，即闭浸入 `i` 的像。次数为
  -- `Y` 在 `X` 中的余维数的两倍。
  𝓗_[Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)]^(2 * (d - m))(TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X); ℚ)

/-- 设 `i : Y → X` 是维数分别为 `m,d` 的光滑复概形之间的闭浸入。令 `S =
i(Y(ℂ))`，`c = d-m`。在 `i(z)` 处选定的法向坐标卡上，其中 `z ∈ Y(ℂ)`，这里给出
`V ↦ H^{2c}(V,V \ S;ℚ)` 的层化的一个截面。取
`H^{2c}(ℂ^c,ℂ^c \ {0};ℚ)` 中在复定向类上取值为 `1` 的类，沿法向坐标将其拉回，
再作层化，即得到该截面。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartSheafSection (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSheaf X Y i m d).presheaf.obj
      (op (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z)) :=
  (_root_.OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular.supportRelativeCohomologyToSheaf (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
    (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) (2 * (d - m))).app _
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclass X Y i m d z
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z) (le_refl _))

/-- 设 `i : Y → X` 是维数分别为 `m,d` 的光滑复概形之间的闭浸入。令 `S =
i(Y(ℂ))`，`c = d-m`。设 `z ∈ Y(ℂ)`，且 `x` 位于 `i(z)` 处选定的法向坐标卡内。
这里给出 `V ↦ H^{2c}(V,V \ S;ℚ)` 的层化中的一个芽。它是在 `x` 处取以下拉回的芽，
即将 `H^{2c}(ℂ^c,ℂ^c \ {0};ℚ)` 中在复定向类上取值为 `1` 的类
沿法向坐标拉回。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclassGerm (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y)
    (x : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)
    (hx : x ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSheaf X Y i m d).presheaf.stalk x :=
  _root_.OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular.supportRelativeCohomologyGerm (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
    (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) (2 * (d - m))
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z) x hx
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclass X Y i m d z
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z) (le_refl _))

set_option backward.isDefEq.respectTransparency false in
/-- 由环境空间中的重叠定理，支撑集上各坐标卡给出的芽相等。 -/
theorem smoothClosedSupportChartCoclassGerm_eq
    (z z' : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y) (x : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)
    (hxS : x ∈ Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i))
    (hx : x ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z)
    (hx' : x ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z') :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclassGerm X Y i m d z x hx =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclassGerm X Y i m d z' x hx' := by
  obtain ⟨W, hW, hW', hxW, heq⟩ := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_open_smoothClosedSupportChartCoclass_eq
    X Y i m d z z' x hxS hx hx'
  apply _root_.OAI.AlgebraicTopology.Support.RelativeCohomologyEq.Singular.supportRelativeCohomologyGerm_eq_of_restrict_eq
    (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) (2 * (d - m))
    (U := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z)
    (V := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z')
    hW hW' x hxW
  simpa only [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclass_restrict] using heq

/-- 在闭像之外，坐标卡给出的上同调类的芽为零。 -/
theorem smoothClosedSupportChartCoclassGerm_eq_zero
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y) (x : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)
    (hx : x ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z)
    (hxS : x ∉ Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclassGerm X Y i m d z x hx = 0 :=
  _root_.OAI.AlgebraicTopology.Support.RelativeCohomologyEq.Singular.supportRelativeCohomologyGerm_eq_zero_of_not_mem
    (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) (2 * (d - m))
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isClosed_range_map_of_closedImmersion i)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z) x hx hxS
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclass X Y i m d z
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z) (le_refl _))

open scoped Classical in
/-- 设 `i : Y → X` 是维数分别为 `m,d` 的光滑复概形之间的闭浸入。令 `S =
i(Y(ℂ))`，`c = d-m`。这里给出在 `x` 处的茎中的一个元素，所用的层是 `V ↦
H^{2c}(V,V \ S;ℚ)` 的层化。在 `S` 之外该元素为零。在 `S` 上，
它是在 `x` 处选定的法向坐标卡中，将 `H^{2c}(ℂ^c,ℂ^c \ {0};ℚ)` 中在复定向类上取值为 `1` 的类
拉回后所得的芽。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk (x : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSheaf X Y i m d).presheaf.stalk x :=
  if hxS : x ∈ Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) then
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclassGerm X Y i m d hxS.choose x
      (by simpa only [hxS.choose_spec] using
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.mem_smoothClosedSupportChartOpen X Y i m d hxS.choose)
  else 0

/-- 归一化的芽族与每张坐标卡给出的芽一致，
支撑集以外的点也不例外。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk_eq_chartGerm
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y) (x : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)
    (hx : x ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk X Y i m d x =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclassGerm X Y i m d z x hx := by
  by_cases hxS : x ∈ Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)
  · rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk, dite_eq_left hxS]
    exact smoothClosedSupportChartCoclassGerm_eq X Y i m d
      hxS.choose z x hxS _ hx
  · rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk, dite_eq_right hxS]
    exact (smoothClosedSupportChartCoclassGerm_eq_zero X Y i m d z x hx hxS).symm

@[simp] theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk_eq_zero
    (x : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) (hxS : x ∉ Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk X Y i m d x = 0 := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk, dite_eq_right hxS]

/-- 利用各坐标卡和支撑集的开补集，可证明
整族归一化的茎元素局部可表。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk_locallyRepresentable :
    ∀ x : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X,
      ∃ (U : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) (_ : x ∈ U)
        (s : (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSheaf X Y i m d).presheaf.obj (op U)),
        ∀ (y : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) (hy : y ∈ U),
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSheaf X Y i m d).presheaf.germ U y hy s =
            _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk X Y i m d y := by
  intro x
  by_cases hxS : x ∈ Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)
  · obtain ⟨z, rfl⟩ := hxS
    refine ⟨_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartOpen X Y i m d z,
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.mem_smoothClosedSupportChartOpen X Y i m d z,
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartSheafSection X Y i m d z, ?_⟩
    exact fun y hy ↦ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk_eq_chartGerm X Y i m d z y hy).symm
  · let U : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :=
      ⟨(Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i))ᶜ, (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isClosed_range_map_of_closedImmersion i).isOpen_compl⟩
    refine ⟨U, hxS, 0, ?_⟩
    intro y hy
    rw [map_zero, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk_eq_zero X Y i m d y hy]

/-- 设 `i : Y → X` 是维数分别为 `m,d` 的光滑复概形之间的闭浸入。令 `S =
i(Y(ℂ))`，`c = d-m`。这里给出 `V ↦ H^{2c}(V,V \ S;ℚ)` 的层化的一个整体截面，
它由 `S` 之外的零截面与各法向坐标卡中相应的拉回粘合而成。被拉回的是 `H^{2c}(ℂ^c,ℂ^c \
{0};ℚ)` 中在复定向类上取值为 `1` 的类。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSection :
    -- `𝓗^{2(d-m)}_{Y(ℂ)}` 在 `X(ℂ)` 上的一个整体截面。
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassSheaf X Y i m d).presheaf.obj
      -- 整个 `X(ℂ)`。
      (op ⊤) :=
  _root_.OAI.AlgebraicTopology.Sheaf.MapOfLocalStalks.TopCat.sectionOfLocallyRepresentable _
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk X Y i m d)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportCoclassStalk_locallyRepresentable X Y i m d)

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.SmoothPairCoclassSection

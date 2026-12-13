/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.Smooth.AffineRelativeDimension

open _root_.AlgebraicGeometry

/-!
# 等维光滑仿射邻域

标准光滑仿射表示诱导一个相对维数相同的
光滑概形态射。借助这一转换，可将典范奇异分层的
局部维数界用于法坐标定理，证明中只需用到
各仿射坐标图内部的等维性。
-/

noncomputable section

open _root_.CategoryTheory

section

open _root_.RingHom

universe u

/-- 限制到源和目标的仿射坐标图后，所得态射光滑，其相对维数等于
相应标准光滑环表示的相对维数。 -/
theorem smoothOfRelativeDimension_resLE_of_isStandardSmooth
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) {n : ℕ}
    (hstd : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (f.resLE U V e) := by
  let : IsAffine U := hU
  let : IsAffine V := hV
  rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
  let : (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension n))).RespectsIso :=
    toMorphismProperty_respectsIso_iff.mp
      (locally_respectsIso isStandardSmoothOfRelativeDimension_respectsIso)
  exact (MorphismProperty.arrow_mk_iso_iff
    (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension n)))
      (arrowResLEAppIso f U V e)).mpr
        (locally_of isStandardSmoothOfRelativeDimension_respectsIso _ hstd)

set_option backward.isDefEq.respectTransparency false in
/-- 复概形的标准光滑仿射开集是一个具有相同相对维数的
光滑复概形。 -/
theorem smoothOfRelativeDimension_affineOpen_of_isStandardSmooth
    {X : Scheme} (f : X ⟶ Spec ↧ℂ) {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (hstd : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (U.ι ≫ f) := by
  let g := f.resLE ⊤ U (by simp)
  let : SmoothOfRelativeDimension n g :=
    smoothOfRelativeDimension_resLE_of_isStandardSmooth f (isAffineOpen_top _) hU _ hstd
  have h := smoothOfRelativeDimension_comp n 0 g (⊤ : (Spec ↧ℂ).Opens).ι
  simpa only [Nat.add_zero, g, Scheme.Hom.resLE_comp_ι] using h

end

end

end OAI.AlgebraicGeometry.Smooth.AffineRelativeDimension

/-
Copyright (c) 2026 The AINTLIB contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AINTLIB ModularCurves project

ForMathlib (OURS, not vendored): upstream candidate.
This file has been modified.
-/
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 齐次化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.Homogenization.PolynomialHomogenization

noncomputable section

/-

ForMathlib（本项目自有代码，并非随附的外部代码），拟向上游提交。
-/

/-!
# 多元多项式的齐次化

利用 `Option σ` 添加一个变量，以 `none` 为齐次化变量，
并以 `some i` 作为原变量 `i` 的像。
-/

open Finset _root_.MvPolynomial

variable {R S σ : Type*} [CommSemiring R] [CommSemiring S]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- 将额外变量 `none` 置为一，并把每个变量 `some i` 映回 `i`。 -/
def dehomogenizeOption (R : Type*) [CommSemiring R] :
    MvPolynomial (Option σ) R →+* MvPolynomial σ R :=
  eval₂Hom C fun
    | none => 1
    | some i => X i

@[simp]
lemma dehomogenizeOption_C (r : R) :
    dehomogenizeOption (σ := σ) R (C r) = C r :=
  eval₂Hom_C _ _ _

@[simp]
lemma dehomogenizeOption_X_none :
    dehomogenizeOption (σ := σ) R (X none) = 1 := by
  simp [dehomogenizeOption]

@[simp]
lemma dehomogenizeOption_X_some (i : σ) :
    dehomogenizeOption (σ := σ) R (X (some i)) = X i := by
  simp [dehomogenizeOption]

@[simp]
lemma dehomogenizeOption_rename_some (p : MvPolynomial σ R) :
    dehomogenizeOption (σ := σ) R (rename some p) = p := by
  have h : (dehomogenizeOption (σ := σ) R).comp (rename some).toRingHom = RingHom.id _ := by
    refine ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · simp
    · simp
  exact RingHom.congr_fun h p

/-- 将 `p` 齐次化到 `n` 次，所用的额外变量为 `none`。

若 `n < p.totalDegree`，则只保留次数至多为 `n` 的齐次分量。
-/
def homogenizeOption (p : MvPolynomial σ R) (n : ℕ) : MvPolynomial (Option σ) R :=
  ∑ i ∈ range (n + 1),
    rename some (homogeneousComponent i p) * X none ^ (n - i)

lemma homogenizeOption_isHomogeneous (p : MvPolynomial σ R) (n : ℕ) :
    (homogenizeOption p n).IsHomogeneous n := by
  refine IsHomogeneous.sum (range (n + 1)) _ n ?_
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hleft : IsHomogeneous
      (rename some (homogeneousComponent i p) : MvPolynomial (Option σ) R) i :=
    (homogeneousComponent_isHomogeneous i p).rename_isHomogeneous
  have hright : (X none ^ (n - i) : MvPolynomial (Option σ) R).IsHomogeneous (n - i) :=
    isHomogeneous_X_pow none (n - i)
  simpa [Nat.add_sub_of_le hi'] using hleft.mul hright

lemma dehomogenizeOption_homogenizeOption (p : MvPolynomial σ R) (n : ℕ)
    (h : p.totalDegree ≤ n) :
    dehomogenizeOption (σ := σ) R (homogenizeOption p n) = p := by
  rw [homogenizeOption, map_sum]
  simp only [map_mul, dehomogenizeOption_rename_some, map_pow,
    dehomogenizeOption_X_none, one_pow, mul_one]
  calc
    _ = ∑ i ∈ range (p.totalDegree + 1), homogeneousComponent i p := by
      apply (sum_subset (range_mono (Nat.succ_le_succ h)) ?_).symm
      intro i _ hi
      apply homogeneousComponent_eq_zero
      have hi' : ¬ i ≤ p.totalDegree := by
        simpa only [mem_range, Nat.lt_succ_iff] using hi
      exact Nat.lt_of_not_ge hi'
    _ = p := sum_homogeneousComponent p

private lemma map_homogeneousComponent (g : R →+* S) (p : MvPolynomial σ R) (n : ℕ) :
    map g (homogeneousComponent n p) = homogeneousComponent n (map g p) := by
  ext d
  rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

lemma homogenizeOption_map (g : R →+* S) (p : MvPolynomial σ R) (n : ℕ) :
    homogenizeOption (map g p) n = map g (homogenizeOption p n) := by
  simp only [homogenizeOption, map_sum, map_mul, map_pow, map_rename, map_X,
    map_homogeneousComponent]

/-- 将一族关系按指定的次数分别齐次化后所生成的齐次理想。 -/
def homogenizedIdeal {κ : Type*} (g : κ → MvPolynomial σ R) (d : κ → ℕ) :
    HomogeneousIdeal (homogeneousSubmodule (Option σ) R) :=
  ⟨Ideal.span (Set.range fun j ↦ homogenizeOption (g j) (d j)),
    Ideal.homogeneous_span _ _ fun _ hx ↦ by
      obtain ⟨j, rfl⟩ := hx
      exact ⟨d j, (mem_homogeneousSubmodule _ _).mpr
        (homogenizeOption_isHomogeneous (g j) (d j))⟩⟩

lemma homogenizedIdeal_toIdeal {κ : Type*} (g : κ → MvPolynomial σ R) (d : κ → ℕ) :
    (homogenizedIdeal g d).toIdeal =
      Ideal.span (Set.range fun j ↦ homogenizeOption (g j) (d j)) :=
  rfl

lemma map_homogenizedIdeal {κ : Type*} (f : R →+* S) (g : κ → MvPolynomial σ R)
    (d : κ → ℕ) :
    Ideal.map (map (σ := Option σ) f) (homogenizedIdeal g d).toIdeal =
      (homogenizedIdeal (fun j ↦ map (σ := σ) f (g j)) d).toIdeal := by
  rw [homogenizedIdeal_toIdeal, homogenizedIdeal_toIdeal, Ideal.map_span]
  congr 1
  rw [← Set.range_comp']
  apply congrArg Set.range
  funext j
  exact (homogenizeOption_map f (g j) (d j)).symm

lemma map_dehomogenizeOption_homogenizedIdeal {κ : Type*}
    (g : κ → MvPolynomial σ R) (d : κ → ℕ)
    (h : ∀ j, (g j).totalDegree ≤ d j) :
    Ideal.map (dehomogenizeOption (σ := σ) R) (homogenizedIdeal g d).toIdeal =
      Ideal.span (Set.range g) := by
  rw [homogenizedIdeal_toIdeal, Ideal.map_span]
  congr 1
  rw [← Set.range_comp']
  apply congrArg Set.range
  funext j
  exact dehomogenizeOption_homogenizeOption (g j) (d j) (h j)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.Homogenization.PolynomialHomogenization

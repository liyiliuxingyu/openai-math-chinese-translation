/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic

namespace OAI.AlgebraicGeometry.Stratification.ClosedFiltration

open _root_.AlgebraicGeometry

/-!
# 将典范光滑分解表示为闭滤过

该滤过反单调，相邻闭支撑之差即相应的光滑片段。
从指标等于已有有限列表的长度开始，后续各项均为空集。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]

@[simp] theorem reducedSmoothClosedFiltration_zero (S : Closeds X) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S 0 = S := rfl

@[simp] theorem reducedSmoothClosedFiltration_succ (S : Closeds X) (k : ℕ) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S (k + 1) =
      _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S k) := rfl

theorem reducedSmoothClosedFiltration_succ_start (S : Closeds X) (k : ℕ) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S (k + 1) =
      _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f S) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reducedSmoothClosedFiltration_succ, ih, reducedSmoothClosedFiltration_succ]

@[simp] theorem reducedClosedSingularRemainder_bot :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f ⊥ = ⊥ :=
  le_bot_iff.mp (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSingularRemainder_le f ⊥)

@[simp] theorem reducedSmoothClosedFiltration_bot (k : ℕ) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f ⊥ k = ⊥ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [reducedSmoothClosedFiltration_succ, ih, reducedClosedSingularRemainder_bot]

theorem reducedSmoothClosedFiltration_succ_le (S : Closeds X) (k : ℕ) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S (k + 1) ≤ _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S k :=
  _root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSingularRemainder_le f _

theorem reducedSmoothClosedFiltration_antitone (S : Closeds X) :
    Antitone (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S) :=
  antitone_nat_of_succ_le (reducedSmoothClosedFiltration_succ_le f S)

theorem reducedSmoothClosedFiltration_le (S : Closeds X) (k : ℕ) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S k ≤ S :=
  reducedSmoothClosedFiltration_antitone f S (Nat.zero_le k)

/-- 相邻两级之差均为相应光滑局部闭浸入的像。 -/
theorem reducedSmoothClosedFiltration_layer (S : Closeds X) (k : ℕ) :
    Set.range (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPieceι f (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S k)) =
      (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S k : Set X) \
        (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S (k + 1) : Set X) :=
  _root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPiece_range f _

variable [PerfectField K] [NoetherianSpace X]

/-- 终止指标等于有限列表的长度。 -/
theorem reducedSmoothClosedFiltration_length (S : Closeds X) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration f S (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedSmoothStratification f S).length = ⊥ := by
  induction S using (wellFounded_lt (α := Closeds X)).induction with
  | h S ih =>
    by_cases hS : S = ⊥
    · subst S
      exact reducedSmoothClosedFiltration_bot f _
    · have hlen : (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedSmoothStratification f S).length =
          (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedSmoothStratification f (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f S)).length + 1 := by
        rw [_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedSmoothStratification, ite_eq_right hS, List.length_cons]
      rw [hlen, reducedSmoothClosedFiltration_succ_start]
      exact ih _ (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSingularRemainder_lt f S hS)

end

end

end OAI.AlgebraicGeometry.Stratification.ClosedFiltration

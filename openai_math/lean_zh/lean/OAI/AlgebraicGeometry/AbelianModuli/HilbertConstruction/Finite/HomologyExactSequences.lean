/-
Copyright (c) 2026 The AINTLIB contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AINTLIB ModularCurves project

ForMathlib (OURS, not vendored): upstream candidate.
This file has been modified.
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian.FiniteExact
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同调正合列 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.HomologyExactSequences.FiniteHomology

noncomputable section

/-

ForMathlib（本项目编写，非外部引入）：拟提交上游。
-/

open _root_.CategoryTheory

universe u v w

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {ι : Type w} {c : ComplexShape ι}
variable {S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)}

/-- 在复形短正合列中，若第三个复形在某一次数的同调有限生成，
且第二个复形在后继次数的同调有限生成，则第一个复形
在该后继次数的同调有限生成。 -/
theorem finite_homology_X1 (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j)
    [Module.Finite R (S.X₃.homology i)] [Module.Finite R (S.X₂.homology j)] :
    Module.Finite R (S.X₁.homology j) :=
  Noetherian.FiniteExact.noetherian_finite_of_exact _ _
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hS.homology_exact₁ i j hij))

/-- 在没有前驱的次数上，若中间复形的同调有限生成，
则第一个复形的同调有限生成。 -/
theorem finite_homology_X1_of_not_rel (hS : S.ShortExact) (j : ι)
    (hj : ∀ i, ¬ c.Rel i j) [Module.Finite R (S.X₂.homology j)] :
    Module.Finite R (S.X₁.homology j) := by
  let := hS.mono_f
  let : Mono (HomologicalComplex.homologyMap S.f j) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S.f j hj
  exact Module.Finite.of_injective (HomologicalComplex.homologyMap S.f j).hom
    ((ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap S.f j)).mp inferInstance)

/-- 在复形短正合列中，若第一个和第三个复形在某一次数的同调有限生成，
则第二个复形在该次数的同调有限生成。 -/
theorem finite_homology_X2 (hS : S.ShortExact) (i : ι)
    [Module.Finite R (S.X₁.homology i)] [Module.Finite R (S.X₃.homology i)] :
    Module.Finite R (S.X₂.homology i) :=
  Noetherian.FiniteExact.noetherian_finite_of_exact _ _
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hS.homology_exact₂ i))

/-- 在复形短正合列中，若第二个复形在某一次数的同调有限生成，
且第一个复形在后继次数的同调有限生成，则第三个复形
在原次数的同调有限生成。 -/
theorem finite_homology_X3 (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j)
    [Module.Finite R (S.X₂.homology i)] [Module.Finite R (S.X₁.homology j)] :
    Module.Finite R (S.X₃.homology i) :=
  Noetherian.FiniteExact.noetherian_finite_of_exact _ _
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hS.homology_exact₃ i j hij))

/-- 在以自然数为指标的上链复形的短正合列中，若中间复形与第三个复形
在每一次数的同调均有限生成，则第一个复形
在每一次数的同调也都有限生成。 -/
theorem finite_homology_X1_up_nat
    {S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ)} (hS : S.ShortExact)
    [∀ n, Module.Finite R (S.X₂.homology n)] [∀ n, Module.Finite R (S.X₃.homology n)]
    (n : ℕ) : Module.Finite R (S.X₁.homology n) := by
  cases n with
  | zero =>
      apply finite_homology_X1_of_not_rel hS 0
      simp [ComplexShape.up_Rel]
  | succ n =>
      exact finite_homology_X1 hS n (n + 1) (by simp [ComplexShape.up_Rel])

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.HomologyExactSequences.FiniteHomology

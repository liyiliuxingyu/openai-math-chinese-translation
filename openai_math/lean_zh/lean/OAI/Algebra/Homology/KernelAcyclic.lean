/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
This file has been modified.
-/
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 核的无环性 -/

namespace OAI.Algebra.Homology.KernelAcyclic.HomologicalComplex

open _root_.HomologicalComplex

/-!
# 核为无环复形的复形满态射

在阿贝尔范畴中，复形的满态射与其核构成短正合列。
因此，由同调长正合列可得该满态射的两个条件等价，
即它是拟同构与它的核无环。

其中一个方向对任意复形形状均成立。反向命题在这里针对非负次上链复形
表述，此时为证明连接映射为零所用的 `n + 1` 次总是存在。
-/

open _root_.CategoryTheory Limits

variable {C : Type*} [Category C] [Abelian C]
variable {ι : Type*} {c : ComplexShape ι} {A B : HomologicalComplex C c}

/-- 复形之间既是满态射又是拟同构的映射的核无环。 -/
lemma kernel_acyclic_of_epi_of_quasiIso (f : A ⟶ B) [Epi f] [QuasiIso f] :
    (kernel f).Acyclic := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.kernelSequence_exact f }
  exact hS.acyclic_X₁ (by dsimp [S]; infer_instance)

/-- 若非负次上链复形之间的满态射的核无环，则该满态射是拟同构。 -/
lemma quasiIso_of_epi_of_kernel_acyclic
    {A B : CochainComplex C ℕ} (f : A ⟶ B) [Epi f]
    (h : (kernel f).Acyclic) : QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.kernelSequence_exact f }
  have hmono : Mono (homologyMap f n) :=
    (hS.homology_exact₂ n).mono_g ((h n).isZero_homology.eq_of_src _ _)
  have hepi : Epi (homologyMap f n) :=
    (hS.homology_exact₃ n (n + 1) (by simp)).epi_f
      ((h (n + 1)).isZero_homology.eq_of_tgt _ _)
  exact @isIso_of_mono_of_epi C _ _ _ _ (homologyMap f n) hmono hepi

end OAI.Algebra.Homology.KernelAcyclic.HomologicalComplex

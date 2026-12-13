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
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

namespace OAI.AlgebraicGeometry.Smooth.Locus

open _root_.AlgebraicGeometry

/-!
# 限制到光滑点集

本文件证明，将局部有限表示的概形态射限制到其光滑点集，
得到的态射是光滑的。
-/

noncomputable section

open _root_.CategoryTheory

section

universe u

variable {X Y : Scheme.{u}}

/-- 将局部有限表示态射的源限制到光滑点集后，
所得态射是光滑的。 -/
lemma Scheme.Hom.smooth_restrict_smoothLocus
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    Smooth (f.smoothLocus.ι ≫ f) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  simp

end

end

end OAI.AlgebraicGeometry.Smooth.Locus

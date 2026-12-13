/-
Copyright 2026 The Formal Conjectures Authors.

The statement is adapted from FormalConjectures.Millennium.Poincare,
based on Junyan Xu’s formalization in Mathlib.Geometry.Manifold.PoincareConjecture.
Copyright (c) 2024 Junyan Xu. All rights reserved.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
import OAI.Geometry.ExoticSphere
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-!
# 四维光滑 Poincaré 猜想

具有非标准光滑结构的四维球面在 `Type` 中给出一个反例。沿
`ULift.down` 拉回其图册，就在每个宇宙中得到一个与之微分同胚的流形。
由它与标准球面的同胚可得 Hausdorff 性及同伦等价。
-/

universe u

namespace OAI.Geometry.SmoothPoincareClearing

open scoped _root_.Manifold ContDiff ContinuousMap

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(Metric.sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

/-- 任何与标准球面同伦等价的 `n` 维 Hausdorff 光滑流形
都与该标准球面微分同胚。 -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

/-- 四维光滑 Poincaré 猜想不成立。 -/
theorem smooth_dimension_four_false : ¬ SmoothConjectureFor.{u} 4 := by
  intro h
  obtain ⟨M, t, c, m, e, hempty⟩ :=
    ExoticSphere.exists_homeomorph_isEmpty_diffeomorph_sphere_four
  let : ChartedSpace (ℝ^4) (ULift.{u} M) :=
    { atlas := Homeomorph.ulift.transOpenPartialHomeomorph '' atlas (ℝ^4) M
      chartAt x := Homeomorph.ulift.transOpenPartialHomeomorph (chartAt (ℝ^4) x.down)
      mem_chart_source x := mem_chart_source (ℝ^4) x.down
      chart_mem_atlas x := ⟨_, chart_mem_atlas (ℝ^4) x.down, rfl⟩ }
  have : IsManifold (𝓡 4) ∞ (ULift.{u} M) := by
    refine { compatible := ?_ }
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    -- 拉回坐标图之间的过渡映射与原过渡映射按定义相等。
    change a.symm.trans b ∈ contDiffGroupoid ∞ (𝓡 4)
    exact (contDiffGroupoid ∞ (𝓡 4)).compatible ha hb
  -- 在选定的坐标图中，两个映射的坐标表示都与恒等映射相同。
  let d : ULift.{u} M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M :=
    { toEquiv := Equiv.ulift
      contMDiff_toFun x := contMDiffAt_iff.mpr ⟨Homeomorph.ulift.continuous.continuousAt,
        (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 4) (n := ∞) (x := x.down))).2⟩
      contMDiff_invFun x := contMDiffAt_iff.mpr ⟨Homeomorph.ulift.symm.continuous.continuousAt,
        (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 4) (n := ∞) (x := x))).2⟩ }
  let E := d.toHomeomorph.trans e
  have := E.symm.t2Space
  obtain ⟨f⟩ := h (ULift.{u} M) E.toHomotopyEquiv
  exact hempty.false (d.symm.trans f)

end OAI.Geometry.SmoothPoincareClearing

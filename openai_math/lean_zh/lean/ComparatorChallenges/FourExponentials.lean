/-
Copyright 2025 The Formal Conjectures Authors.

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
module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

/-!
# 关于指数值的猜想与定理

*参考资料* [维基百科](https://en.wikipedia.org/wiki/Four_exponentials_conjecture)
-/

@[expose] public section

open Complex

namespace OAI.NumberTheory.Transcendence.Exponential

/--
**四指数猜想**
设 $x_0, x_1$ 和 $y_0, y_1$ 是两对复数，每对中的两个数都在 $\mathbb Q$ 上线性无关，
则至少有一个 $e^{x_i y_j}$ 是超越数。
-/
theorem four_exponentials_conjecture (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y) :
    ∃ i j : Fin 2, Transcendental ℚ (exp (x i * y j)) := by
  sorry

/--
若四指数猜想成立，则对任一无理数 $t$，
$2^t$ 和 $3^t$ 中至少有一个是超越数。
-/
theorem two_pow_three_pow_transcendental (t : ℝ) (h : Irrational t) :
    Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ) := by
  sorry

end OAI.NumberTheory.Transcendence.Exponential

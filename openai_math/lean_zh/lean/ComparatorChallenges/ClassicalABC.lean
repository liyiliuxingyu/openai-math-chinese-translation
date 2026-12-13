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
# *abc* 猜想

*参考资料* [维基百科](https://en.wikipedia.org/wiki/Abc_conjecture)
-/

@[expose] public section

namespace OAI.NumberTheory.ABC

/--
`n` 的根基是 `n` 的所有不同素因子的乘积。
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/--
用 `q(a, b, c)` 表示三元组 `(a, b, c)` 的品质，定义为 `q(a,b,c) = log (c) / log (rad(abc))`。
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
对每个正实数 `ε`，只有有限多个两两互素的正整数三元组 `(a, b, c)`
同时满足 `a + b = c` 和 `c > rad(abc)^(1+ε)`。
-/
theorem abc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  sorry

/--
对每个正实数 `ε`，存在常数 `K_ε`，使得对所有两两互素的正整数三元组
`(a, b, c)`，只要 `a + b = c`，就有 `c < K_ε rad(abc)^(1+ε)`。
-/
theorem abc.variants.lt_constant_mul (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  sorry

/--
对每个正实数 `ε`，只有有限多个两两互素的正整数三元组 `(a, b, c)`
同时满足 `a + b = c` 和 `q(a, b, c) > 1 + ε`。
-/
theorem abc.variants.quality (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  sorry

end OAI.NumberTheory.ABC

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
# Schanuel 猜想

*参考资料* [维基百科](https://en.wikipedia.org/wiki/Schanuel%27s_conjecture)
-/

@[expose] public section

open scoped Real Complex
open IntermediateField

namespace OAI.NumberTheory.Transcendence

/--
给定任意 $n$ 个在 $\mathbb{Q}$ 上线性无关的复数 $\{z_1, ..., z_n\}$，
则域 $\mathbb{Q}(z_1, ..., z_n, e^{z_1}, ..., e^{z_n})$
在 $\mathbb{Q}$ 上的超越次数至少为 $n$。
-/
theorem schanuel (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z) :
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) := by
  sorry

end OAI.NumberTheory.Transcendence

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
/-
由 Beal 猜想推出该结论的论证见 Formal Conjectures。
https://github.com/google-deepmind/formal-conjectures/blob/9ffa7bd5a460631db90ce965bf3121f3d66d31fb/FormalConjectures/Wikipedia/BealConjecture.lean#L60-L87

证明使用了 Mathlib 中将问题化到各底数互素情形的约化。
https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/FLT/Basic.lean#L216-L234
-/
import Mathlib.NumberTheory.FLT.Basic
import OAI.NumberTheory.Beal.GCD
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
namespace OAI.NumberTheory.Beal

/-- 先将三个底数都除以它们的最大公因数，
再应用 Beal 猜想，即得费马大定理。 -/
theorem fermatLastTheorem : FermatLastTheorem := by
  intro n hn
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hg heq
  have h := BealConjecture.beal_conjecture ha hb hc hn hn hn heq
  rw [hg] at h
  exact lt_irrefl 1 h

end OAI.NumberTheory.Beal

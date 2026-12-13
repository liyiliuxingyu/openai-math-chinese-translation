/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Algebra.Homology.ComplexShape

namespace OAI.Algebra.Homology.Notation

/-!
# 上同调复形形状的记号

`ℤᵘᵖ` 表示以整数为指标的上同调复形形状，其中微分使次数
增加一。
-/

section

/-- `ℤᵘᵖ` 即 `ComplexShape.up ℤ`，是以整数为次数的上同调复形形状。其
可能非零的微分具有类型 `K.X n ⟶ K.X (n + 1)`。 -/
notation "ℤᵘᵖ" => ComplexShape.up Int

end

end OAI.Algebra.Homology.Notation

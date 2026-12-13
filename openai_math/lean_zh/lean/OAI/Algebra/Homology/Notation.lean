import Mathlib.Algebra.Homology.ComplexShape
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 记号 -/

namespace OAI.Algebra.Homology.Notation

/-!
# 上同调型复形形状的记号

`ℤᵘᵖ` 表示以整数为指标的上同调型复形形状，其微分将次数
增加一。
-/

/-- `ℤᵘᵖ` 即 `ComplexShape.up ℤ`，是以整数为指标的上同调型复形形状，其中
可能非零的微分具有类型 `K.X n ⟶ K.X (n + 1)`。 -/
notation "ℤᵘᵖ" => ComplexShape.up Int

end OAI.Algebra.Homology.Notation

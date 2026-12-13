import OAI.Combinatorics.TreeEdit.FiniteLowerBound
import OAI.Combinatorics.TreeEdit.TorusLowerBound
import OAI.Combinatorics.TreeEdit.RandomCode
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-!
# 二进制串编辑距离的嵌入失真

对于每个充分大的长度上限，嵌套有限周期构造和圆周树构造
分别独立地给出同一个下界，目标空间为不加限制的实 ℓ₁
空间。定长转换定理适用于基数不超过给定上界的任意有限
字母表上的所有词，宽度为 `M ^ 2`，长度为 `M ^ 3`。
-/

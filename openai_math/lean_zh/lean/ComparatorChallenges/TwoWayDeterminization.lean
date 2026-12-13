import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace TwoWayComplementation

open scoped SetRel

/-- 自反传递闭包，包括空路径。 -/
def relStar {α : Type*} (R : SetRel α α) : SetRel α α :=
  {(x, y) | Relation.ReflTransGen (fun a b => (a, b) ∈ R) x y}

/-- 只读双向非确定性有限自动机（2NFA）。两个端标记为 `Sum.inl 0` 和 `Sum.inl 1`。
    移动代码 0、1、2 分别表示左移、停留、右移。 -/
structure TwoNFA (Sigma Q : Type*) where
  /-- 自动机从左端标记出发时的初始状态。 -/
  initial : Q
  /-- 在某次有限运行中一旦出现就表示接受的状态。 -/
  accepting : Set Q
  /-- 由当前状态和读入符号决定的允许的下一状态与移动方式的组合。 -/
  transition : Q → (Fin 2 ⊕ Sigma) → Set (Q × Fin 3)

/-- 读取带上符号时包含两个不同的端标记，即使输入为空也如此。 -/
def tapeSymbol {Sigma : Type*} (w : List Sigma) (p : Fin (w.length + 2)) : Fin 2 ⊕ Sigma :=
  if hleft : p.val = 0 then .inl 0
  else if hright : p.val = w.length + 1 then .inl 1
  else .inr (w[p.val - 1]'(by omega))

namespace TwoNFA

/-- 一步合法转移要求转移前后的读头位置都在带端标记的输入范围内。 -/
def step {Sigma Q : Type*} (A : TwoNFA Sigma Q) (w : List Sigma) :
    SetRel (Q × Fin (w.length + 2)) (Q × Fin (w.length + 2)) :=
  {(c, d) | ∃ move : Fin 3,
    (d.1, move) ∈ A.transition c.1 (tapeSymbol w c.2) ∧
    (d.2.val : ℤ) = (c.2.val : ℤ) + (move.val : ℤ) - 1}

/-- 若存在一次接受的有限运行则接受，允许运行长度为零。 -/
def language {Sigma Q : Type*} (A : TwoNFA Sigma Q) : Set (List Sigma) :=
  {w | ∃ c, c.1 ∈ A.accepting ∧
    ((A.initial, ⟨0, by omega⟩), c) ∈ relStar (A.step w)}

end TwoNFA

/-- 对每个状态和读入符号，下一状态与移动方式至多有一种组合。 -/
def TwoNFA.Deterministic {Sigma Q : Type*} (A : TwoNFA Sigma Q) : Prop :=
  ∀ q symbol, (A.transition q symbol).Subsingleton

/-- 输入字对应的关系乘积，空积为恒等关系。 -/
def relationProduct {H : Type*} (w : List (SetRel H H)) : SetRel H H :=
  w.foldr SetRel.comp SetRel.id

/-- 源语言由关系乘积非空的字组成。 -/
def sourceLanguage (H : Type*) : Set (List (SetRel H H)) :=
  {w | (relationProduct w).Nonempty}

/-- 两个下界对同一个具有 n 个状态的活性语言见证自动机成立。 -/
theorem explicit_family_main (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : TwoNFA (SetRel (Fin (n - 2)) (Fin (n - 2))) (Fin n),
      A.language = sourceLanguage (Fin (n - 2)) ∧
      (∀ (Q : Type*) [Fintype Q],
        ∀ B : TwoNFA (SetRel (Fin (n - 2)) (Fin (n - 2))) Q,
        B.language = A.languageᶜ →
          (1 / 2 : ℝ) * 2 ^ ((n - 4) / 127) - 1 ≤ (Fintype.card Q : ℝ)) ∧
      (131 ≤ n → ∀ (Q : Type*) [Fintype Q],
        ∀ D : TwoNFA (SetRel (Fin (n - 2)) (Fin (n - 2))) Q,
        D.Deterministic → D.language = A.language →
          (1 / 2 : ℝ) * 2 ^ ((n - 4) / 127) ≤ (Fintype.card Q : ℝ)) := by
  sorry

end TwoWayComplementation

end OAI

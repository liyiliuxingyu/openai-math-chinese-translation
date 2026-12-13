import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace DirectedFeedback

/-- 用自定界的一元编码表示自然数。输出采用显式表示，不作简洁编码。 -/
def natBits (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- 输入及其 NP 证书所采用的显式分帧格式。 -/
def pairBits (p : List Bool × List Bool) : List Bool :=
  natBits p.1.length ++ p.1 ++ p.2

/-- `FinTM2` 已要求栈的个数和控制状态的个数有限。
这里还要求栈字母表有限。 -/
def FiniteAlphabet (M : Turing.FinTM2) : Prop := ∀ k, Finite (M.Γ k)

/-- 对显式编码的输入与证书对，用一台实际的确定性有限字母表机器
检验长度以多项式为界的证书。 -/
structure NPVerifier where
  witnessBound : Polynomial ℕ
  verify : (List Bool × List Bool) → Bool
  computation : Turing.TM2ComputableInPolyTime pairBits (fun b : Bool => [b]) verify
  finiteAlphabet : FiniteAlphabet computation.tm

def NPVerifier.Accepts (V : NPVerifier) (input : List Bool) : Prop :=
  ∃ witness : List Bool, witness.length ≤ V.witnessBound.eval input.length ∧
    V.verify (input, witness) = true

/-- NP 的定义独立于 SAT 和任何困难性断言。 -/
def InNP (language : List Bool → Prop) : Prop :=
  ∃ V : NPVerifier, ∀ input, language input ↔ V.Accepts input

/-- 不含自环的有限有向图，允许方向相反的弧。逐条显式列出每条弧。
不取对称闭包，也不采用无向环的约定。 -/
structure Digraph where
  n : ℕ
  arcs : List (Fin n × Fin n)
  loopless : ∀ e ∈ arcs, e.1 ≠ e.2
  nodup : arcs.Nodup

namespace Digraph

/-- 长度为正的实际简单有向环。将 `r + 1` 个互异顶点按循环顺序列出，
得到所有相邻顶点之间的弧，包括首尾闭合的那条弧。
允许长度为 2 的环，无自环条件排除了长度为 1 的环。 -/
def IsCycle (G : Digraph) {r : ℕ} (c : Fin (r + 1) → Fin G.n) : Prop :=
  Function.Injective c ∧ ∀ i, (c i, c (i + 1)) ∈ G.arcs

/-- 反馈集与每一个实际存在的有向环都有交点。 -/
def Feedback (G : Digraph) (F : Finset (Fin G.n)) : Prop :=
  ∀ (r : ℕ) (c : Fin (r + 1) → Fin G.n), G.IsCycle c → ∃ i, c i ∈ F

/-- 反馈集的最小顶点数。该定义不使用权重，
也不使用辅助的代价预言机。 -/
noncomputable def dfvs (G : Digraph) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k from
    ⟨G.n, Finset.univ, by
      intro r c _
      exact ⟨0, Finset.mem_univ _⟩, by simp⟩)

/-- 顶点和弧的完整显式序列化，包括孤立顶点。 -/
def bits (G : Digraph) : List Bool :=
  ([G.n] ++ List.range G.n ++ [G.arcs.length] ++
    G.arcs.flatMap (fun e => [e.1.val, e.2.val])).flatMap natBits

end Digraph

/-- 输出包含严格为正的整数阈值。 -/
structure GapInstance where
  graph : Digraph
  k : ℕ
  k_pos : 0 < k

def GapInstance.bits (I : GapInstance) : List Bool :=
  natBits I.k ++ I.graph.bits

/-- 由有限字母表机器实现的严格 YES/NO 间隙归约，
运行时间以原始输入比特长度的多项式为界。 -/
structure GapReduction (A : ℝ) (language : List Bool → Prop) where
  construct : List Bool → GapInstance
  computation : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    GapInstance.bits construct
  finiteAlphabet : FiniteAlphabet computation.tm
  completeness : ∀ input, language input →
    (construct input).graph.dfvs ≤ (construct input).k
  soundness : ∀ input, ¬ language input →
    A * ((construct input).k : ℝ) < ((construct input).graph.dfvs : ℝ)

/-- 对所有 NP 语言成立的有向反馈顶点集问题的常数因子近似困难性。 -/
def MainStatement : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ language : List Bool → Prop,
    InNP language → Nonempty (GapReduction A language)

end DirectedFeedback

theorem DirectedFeedback.main : DirectedFeedback.MainStatement := by
  sorry

end OAI

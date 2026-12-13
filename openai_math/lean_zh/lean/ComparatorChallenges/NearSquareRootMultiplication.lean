import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 一致整数乘法中接近平方根量级的对数开销

这一独立表述采用 P192 原有的一维纸带模型。
机器写出完整乘积，将输出带其余部分置为空白，并统计
从初始化到停机期间访问过的所有互异的纸带与地址对。
-/

namespace OAI
namespace Computability

namespace IntegerMultiplication

/-- 转移函数可部分定义的确定性机器恰好执行 n 步的轨迹，尚未检查下一步。 -/
inductive Trace {X : Type*} (step : X → Option X) : X → ℕ → X → Prop
  | nil (x) : Trace step x 0 x
  | cons {x y z n} : step x = some y → Trace step y n z → Trace step x (1+n) z

namespace TM

inductive Move
  | left
  | stay
  | right

namespace Move
def shift : Move → ℤ
  | left => -1
  | stay => 0
  | right => 1
end Move

/-- 以读写头为参照的纸带上，位置 i 的绝对坐标为 `pos + i`。 -/
structure Tape (A : Type*) where
  pos : ℤ
  view : ℤ → A

namespace Tape
variable {A : Type*}

/-- 计算先写入再移动的结果。 -/
def apply (op : A × Move) (T : Tape A) : Tape A :=
  ⟨T.pos + op.2.shift,
    fun i => if i + op.2.shift = 0 then op.1 else T.view (i + op.2.shift)⟩

def absolute (T : Tape A) (i : ℤ) : A := T.view (i - T.pos)

def loaded (blank : A) (s : List A) : Tape A :=
  ⟨0, fun i => match i with
    | .ofNat n => s[n]?.getD blank
    | .negSucc _ => blank⟩

end Tape

variable {A Q I : Type}

structure Config (A Q I : Type) where
  pc : Q
  tape : I → Tape A

abbrev Rule (A Q I : Type) := Q → (I → A) → Option (Q × (I → A × Move))

def advance (m : Rule A Q I) (x : Config A Q I) : Option (Config A Q I) :=
  (m x.pc (fun i => (x.tape i).view 0)).map fun (q, o) =>
    ⟨q, fun i => (x.tape i).apply (o i)⟩

/-- 纸带上恰好写有 s、其余位置均为空白时的绝对坐标内容，
与读写头的当前位置无关。 -/
def whole (blank : A) (s : List A) (T : Tape A) : Prop :=
  T.absolute = (Tape.loaded blank s).absolute

end TM

end IntegerMultiplication

namespace IntegerMultiplication
def bitValue (s : List Bool) : ℕ := s.foldl (fun v b => 2*v + b.toNat) 0

end IntegerMultiplication

namespace NearSquareRoot

open IntegerMultiplication Filter
open scoped Topology

noncomputable def initialConfig {A Q I : Type} (start : Q) (inp : I) (bit : Bool → A)
    (sep blank : A) (x y : List Bool) : TM.Config A Q I := by
  classical
  exact ⟨start, fun i => TM.Tape.loaded blank
    (if i = inp then x.map bit ++ [sep] ++ y.map bit else [])⟩

def VisitsAtMost {A Q I : Type} (m : TM.Rule A Q I) (init : TM.Config A Q I)
    (steps cells : ℕ) : Prop :=
  ∃ visited : Finset (I × ℤ), visited.card ≤ cells ∧
    ∀ u : ℕ, u ≤ steps → ∀ c : TM.Config A Q I,
      Trace (TM.advance m) init u c → ∀ i : I, (i, (c.tape i).pos) ∈ visited

def haltingTimes {A Q I : Type} (m : TM.Rule A Q I)
    (load : List Bool → List Bool → TM.Config A Q I) (n : ℕ) : Set ℕ :=
  {t | ∃ x y, x.length = n ∧ y.length = n ∧ ∃ c,
    Trace (TM.advance m) (load x y) t c ∧ TM.advance m c = none}

/-- 对长度为 `n` 的全部输入对的实际停机时间取最大值。
对于同一台机器，统一采用一个趋于零的额外指数。 -/
def UniformWorstCaseSpec : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (W : ℕ → ℕ) (S : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    (∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (W n : ℝ) ≤ n*(1+Real.log n)^((1 : ℝ) / (2 : ℕ) + δ n)) ∧
    (∀ n : ℕ, 0 < n → IsGreatest
      (haltingTimes m (initialConfig start inp bit sep blank) n) (W n)) ∧
    ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2*n ∧
        bitValue z = bitValue x*bitValue y ∧ VisitsAtMost m init t (S*n)

theorem uniformIntegerMultiplication : UniformWorstCaseSpec := by
  sorry

end NearSquareRoot

namespace IntegerMultiplication

def Goal : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I)
    (start : Q) (m : TM.Rule A Q I)
    (C : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ blank ∧ bit b ≠ sep) ∧ sep ≠ blank ∧
    ∀ (n : ℕ), 0 < n → ∀ (x y : List Bool), x.length = n → y.length = n →
      ∃ (finish : TM.Config A Q I) (t : ℕ) (z : List Bool),
        (∃ initTape : I → TM.Tape A,
          initTape inp = TM.Tape.loaded blank (x.map bit ++ [sep] ++ y.map bit) ∧
          (∀ i, i ≠ inp → initTape i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance m) { pc := start, tape := initTape } t finish) ∧
        TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧
        z.length = 2*n ∧ bitValue z = bitValue x * bitValue y ∧
        (t : ℝ) ≤ C * (n : ℝ) *
          ((max 1 (Nat.clog 2 n) : ℕ) : ℝ) ^ ((1 : ℝ) - (2 : ℝ)⁻¹ ^ (182 : ℕ))

end IntegerMultiplication

/-- 纸带条数固定时，对数开销低于经典界的整数乘法。 -/
theorem IntegerMultiplication.sub_nlogn_integer_multiplication : IntegerMultiplication.Goal := by
  sorry

end Computability
end OAI

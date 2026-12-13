import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 弱指数时间假设（弱 ETH）下的多带机整数乘法

唯一的假设是，即使允许关于输入规模的多项式额外开销，确定性算法求解 3-SAT 时
也无法将以变量个数衡量的时间复杂度的指数部分降低一个幂次量级。

对于每台固定的乘法机，Ω(n√log n) 下界对所有充分大的输入长度
和所有截止时间一致成立。随机化情形的事件要求一次运行在截止时间内
停机并接受，且输出的低 n 位中至多有 n/100 位错误。
在非确定性情形下，假设机器每次接受时的输出都完全正确，所统计的是
存在按时接受并给出输出的运行的那些输入。对均匀抽样的输入，
两种事件的概率阈值均为 2^(-n/100)。

对确定性地计算完整乘积的情形，
用下确界表述其最优对数指数。
-/

namespace OAI.DepthThreeLowerBound

universe uS uK uGamma uQ

def runSteps {S : Type uS} (step : S → Option S) (n : ℕ) (c : Option S) : Option S :=
  (fun oc => oc.bind step)^[n] c

inductive HeadMove
  | left
  | stay
  | right

def HeadMove.apply {Γ : Type uGamma} [Inhabited Γ] : HeadMove → Turing.Tape Γ → Turing.Tape Γ
  | .left, t => t.move Turing.Dir.left
  | .stay, t => t
  | .right, t => t.move Turing.Dir.right

structure MultiTapeCfg (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) [Inhabited Γ] where
  q : Q
  tapes : K → Turing.Tape Γ

abbrev MultiTapeCode (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) :=
  Q → (K → Γ) → Option (Q × (K → Γ) × (K → HeadMove))

def multiTapeUpdate {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (c : MultiTapeCfg K Γ Q) (q : Q) (writes : K → Γ) (moves : K → HeadMove) :
    MultiTapeCfg K Γ Q :=
  ⟨q, fun k => (moves k).apply ((c.tapes k).write (writes k))⟩

def multiTapeStep {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (code : MultiTapeCode K Γ Q) (c : MultiTapeCfg K Γ Q) : Option (MultiTapeCfg K Γ Q) :=
  (code c.q (fun k => (c.tapes k).head)).map fun out =>
    multiTapeUpdate c out.1 out.2.1 out.2.2

structure FiniteMultiTapeMachine where
  K : Type
  [tapeFinite : Fintype K]
  [tapeDecidableEq : DecidableEq K]
  inputTape : K
  Γ : Type
  [alphabetInhabited : Inhabited Γ]
  [alphabetFinite : Fintype Γ]
  Q : Type
  [stateFinite : Fintype Q]
  initialState : Q
  inputSymbol : Bool → Γ
  input_injective : Function.Injective inputSymbol
  input_ne_blank : ∀ b, inputSymbol b ≠ default
  code : MultiTapeCode K Γ Q
  accept : Q → Bool

attribute [instance] FiniteMultiTapeMachine.tapeFinite
  FiniteMultiTapeMachine.tapeDecidableEq FiniteMultiTapeMachine.alphabetInhabited
  FiniteMultiTapeMachine.alphabetFinite FiniteMultiTapeMachine.stateFinite

namespace FiniteMultiTapeMachine

abbrev Cfg (M : FiniteMultiTapeMachine) := MultiTapeCfg M.K M.Γ M.Q

abbrev step (M : FiniteMultiTapeMachine) : M.Cfg → Option M.Cfg :=
  multiTapeStep M.code

def init (M : FiniteMultiTapeMachine) (input : List Bool) : M.Cfg :=
  ⟨M.initialState, fun k =>
    if k = M.inputTape then Turing.Tape.mk₁ (input.map M.inputSymbol)
    else Turing.Tape.mk₁ []⟩

end FiniteMultiTapeMachine

def MultiTapeHaltsIn (M : FiniteMultiTapeMachine) (input : List Bool)
    (output : Bool) (time : ℕ) : Prop :=
  ∃ k ≤ time, ∃ c : M.Cfg,
    runSteps M.step k (some (M.init input)) = some c ∧
    M.step c = none ∧ M.accept c.q = output

end OAI.DepthThreeLowerBound

namespace OAI.Algorithms.SubexponentialSAT.SAT

universe u

abbrev Assignment (V : Type u) := V → Bool

structure Literal (V : Type u) where
  «variable» : V
  positive : Bool
  deriving DecidableEq

abbrev Clause (V : Type u) := Finset (Literal V)
abbrev CNF (V : Type u) := Finset (Clause V)

variable {V : Type u}

def Literal.eval (a : Assignment V) (l : Literal V) : Bool :=
  a l.variable == l.positive

variable [DecidableEq V]

def Clause.eval (a : Assignment V) (C : Clause V) : Bool :=
  decide (∃ l ∈ C, l.eval a = true)

def CNF.eval (a : Assignment V) (F : CNF V) : Bool :=
  decide (∀ C ∈ F, C.eval a = true)

def Satisfiable (F : CNF V) : Prop := ∃ a : Assignment V, F.eval a = true

def WidthAtMost (k : ℕ) (F : CNF V) : Prop := ∀ C ∈ F, C.card ≤ k

end OAI.Algorithms.SubexponentialSAT.SAT

namespace OAI.Algorithms.SubexponentialSAT.Encoding

def encodeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def frame (bits : List Bool) : List Bool :=
  bits.foldr (fun b rest => true :: b :: rest) [false]

def encodeList {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (frame (enc a) ++ encodeList enc as)

def literalCode {n : ℕ} (l : SAT.Literal (Fin n)) : ℕ :=
  2 * l.variable.val + if l.positive then 1 else 0

def clauseNumbers {n : ℕ} (C : SAT.Clause (Fin n)) : List ℕ :=
  (C.image literalCode).sort (· ≤ ·)

def cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) : List (List ℕ) :=
  (F.image clauseNumbers).sort (· ≤ ·)

def encodeCNFBody {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeList (encodeList encodeNat) (cnfNumbers F)

def encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeNat n ++ encodeCNFBody F

end OAI.Algorithms.SubexponentialSAT.Encoding

namespace OAI.Computability

namespace MultitapeWeakETH

open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT

def PowerSavingDecision (answer : ∀ v, SAT.CNF (Fin v) → Bool) : Prop :=
  ∃ (η : ℝ) (C d : ℕ) (M : FiniteMultiTapeMachine), 0 < η ∧ η < 1 ∧
    ∀ v (formula : SAT.CNF (Fin v)), SAT.WidthAtMost 3 formula →
      ∃ t : ℕ, MultiTapeHaltsIn M (Encoding.encodeCNF formula) (answer v formula) t ∧
        (t : ℝ) ≤ (2 : ℝ) ^ (C * (v : ℝ) ^ (1 - η)) *
          (1 + v + (Encoding.encodeCNF formula).length : ℕ) ^ d

noncomputable def satAnswer (v : ℕ) (formula : SAT.CNF (Fin v)) : Bool := by
  classical exact decide (SAT.Satisfiable formula)

def WeakETH : Prop := ¬ PowerSavingDecision satAnswer

end MultitapeWeakETH

namespace IntegerMultiplication

/-- 转移函数可部分定义的确定性机器恰好执行 n 步的轨迹，尚未检查下一步。 -/
inductive Trace {X : Type*} (step : X → Option X) : X → ℕ → X → Prop
  | nil (x) : Trace step x 0 x
  | cons {x y z n} : step x = some y → Trace step y n z → Trace step x (1 + n) z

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

/-- 相对于读写头观察纸带时，位置 i 的绝对坐标为 `pos + i`。 -/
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

def bitValue (s : List Bool) : ℕ := s.foldl (fun v b => 2 * v + b.toNat) 0

end IntegerMultiplication

namespace NearSquareRoot

open IntegerMultiplication

noncomputable def initialConfig {A Q I : Type} (start : Q) (inp : I) (bit : Bool → A)
    (sep blank : A) (x y : List Bool) : TM.Config A Q I := by
  classical
  exact ⟨start, fun i => TM.Tape.loaded blank
    (if i = inp then x.map bit ++ [sep] ++ y.map bit else [])⟩

noncomputable def logScale (n : ℕ) : ℝ := 1 + Real.log n

end NearSquareRoot

namespace MultitapeWeakETH

open IntegerMultiplication

abbrev Word (n : ℕ) := Fin n → Bool

/-- 实际输入带和输出带上的字均以最高有效位在前的顺序存放。 -/
def lowProduct {n : ℕ} (x y : Word n) : Word n := fun index =>
  (bitValue (List.ofFn x) * bitValue (List.ofFn y)).testBit (n - 1 - index.val)

def errors {n : ℕ} (x y : Word n) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card

/-- 初始带内容、控制状态和读写头位置均与输入无关，
另指定两个互不重叠的输入带格区间。 -/
structure InputLayout (A Q I : Type) where
  background : ℕ → TM.Config A Q I
  leftTape : I
  rightTape : I
  leftStart : ℕ → ℤ
  rightStart : ℕ → ℤ
  disjointInputs : ∀ n (i j : Fin n),
    leftTape ≠ rightTape ∨ leftStart n + i.val ≠ rightStart n + j.val

noncomputable def InputLayout.load {A Q I : Type} (layout : InputLayout A Q I)
    (bit : Bool → A) {n : ℕ} (x y : Word n) : TM.Config A Q I := by
  classical
  let base := layout.background n
  exact ⟨base.pc, fun tape => ⟨(base.tape tape).pos, fun offset =>
    let cell := (base.tape tape).pos + offset
    let ix := cell - layout.leftStart n
    let iy := cell - layout.rightStart n
    if hx : tape = layout.leftTape ∧ 0 ≤ ix ∧ ix.toNat < n then bit (x ⟨ix.toNat, hx.2.2⟩)
    else if hy : tape = layout.rightTape ∧ 0 ≤ iy ∧ iy.toNat < n then bit (y ⟨iy.toNat, hy.2.2⟩)
    else (base.tape tape).view offset⟩⟩

/-- 每次选择根据各读写头下的符号确定一次局部转移。
输出区间可随长度而变化，例如可取完整乘积的后缀。 -/
structure Machine where
  Alphabet : Type
  State : Type
  Tapes : Type
  Choice : Type
  [alphabetFinite : Finite Alphabet]
  [stateFinite : Finite State]
  [tapesFinite : Finite Tapes]
  [choiceFintype : Fintype Choice]
  [choiceNonempty : Nonempty Choice]
  bit : Bool → Alphabet
  bit_injective : Function.Injective bit
  sep : Alphabet
  blank : Alphabet
  markers : ∀ b, bit b ≠ sep ∧ bit b ≠ blank
  sep_ne_blank : sep ≠ blank
  input : Tapes
  output : Tapes
  offset : ℕ → ℤ
  start : State
  rule : Choice → TM.Rule Alphabet State Tapes
  accepts : State → Bool
  layout : Option (InputLayout Alphabet State Tapes) := none

attribute [instance] Machine.choiceFintype Machine.choiceNonempty

abbrev Config (M : Machine) := TM.Config M.Alphabet M.State M.Tapes

noncomputable def initial (M : Machine) {n : ℕ} (x y : Word n) : Config M :=
  match M.layout with
  | none =>
    NearSquareRoot.initialConfig M.start M.input M.bit M.sep M.blank (List.ofFn x) (List.ofFn y)
  | some layout => layout.load M.bit x y

/-- 执行选择序列的一个前缀。若运行已经停机，再尝试转移就会失败。 -/
def run (M : Machine) (coins : ℕ → M.Choice) (init : Config M) : ℕ → Option (Config M)
  | 0 => some init
  | t + 1 => (run M coins init t).bind (TM.advance (M.rule (coins t)))

def writes (M : Machine) {n : ℕ} (cfg : Config M) (out : Word n) : Prop :=
  ∀ i, (cfg.tape M.output).absolute (M.offset n + i.val) = M.bit (out i)

def timely (M : Machine) {n : ℕ} (T : ℕ) (seed : Fin (T + 1) → M.Choice)
    (x y out : Word n) : Prop := ∃ t, ∃ ht : t ≤ T, ∃ cfg,
  run M (fun j => seed ⟨min j T, Nat.lt_succ_of_le (min_le_right ..)⟩) (initial M x y) t =
    some cfg ∧ TM.advance (M.rule (seed ⟨t, Nat.lt_succ_of_le ht⟩)) cfg = none ∧
    M.accepts cfg.pc = true ∧ writes M cfg out

noncomputable def density {n : ℕ} (event : Word n → Word n → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter fun xy : Word n × Word n => event xy.1 xy.2).card : ℝ) /
    Fintype.card (Word n × Word n)

noncomputable def accurateDensity (M : Machine) (n T : ℕ) (seed : Fin (T + 1) → M.Choice) :=
  density fun x y : Word n => ∃ out, timely M T seed x y out ∧
    100 * errors out (lowProduct x y) ≤ n

/-- 私有转移调度方案上的概率分布，抽样独立于输入对。
每一时刻选定的规则仍只能看到局部信息。 -/
structure CoinLaw (M : Machine) (T : ℕ) where
  mass : (Fin (T + 1) → M.Choice) → ℝ
  nonneg : ∀ seed, 0 ≤ mass seed
  total : ∑ seed, mass seed = 1

noncomputable def success (M : Machine) (n T : ℕ) (law : CoinLaw M T) : ℝ :=
  ∑ seed, law.mass seed * accurateDensity M n T seed

def Sound (M : Machine) : Prop := ∀ n T seed (x y out : Word n),
  timely M T seed x y out → out = lowProduct x y

noncomputable def nondetDensity (M : Machine) (n T : ℕ) : ℝ :=
  density fun x y : Word n => ∃ seed out, timely M T seed x y out

-- 在证明实现中，假设与机器的复杂度界分别位于不同模块。
-- 启用新缓存，使数值字面量相关的证明在此获得相同的名称。
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

noncomputable def threshold (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 100)

noncomputable def scale (n : ℕ) : ℝ := n * Real.sqrt (Real.logb 2 n)

def LowerBound (event : ℕ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T, event n T → c * scale n ≤ T

def MainStatement : Prop := ∀ M : Machine,
  LowerBound (fun n T => ∃ law, threshold n ≤ success M n T law) ∧
  (Sound M → LowerBound (fun n T => threshold n ≤ nondetDensity M n T))

theorem main_of_weakETH (weak : WeakETH) : MainStatement := by
  sorry

open NearSquareRoot Filter

/-- 对所有正的位宽，同一条固定的确定性规则均在时限内写出完整乘积。 -/
def ExactClock (W : ℕ → ℕ) : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q) (rule : TM.Rule A Q I),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    ∀ n : ℕ, 0 < n → ∀ x y : Word n, ∃ t ≤ W n, ∃ cfg z,
      Trace (TM.advance rule) (initialConfig start inp bit sep blank (List.ofFn x) (List.ofFn y))
        t cfg ∧ TM.advance rule cfg = none ∧ TM.whole blank (z.map bit) (cfg.tape out) ∧
      z.length = 2 * n ∧ bitValue z = bitValue (List.ofFn x) * bitValue (List.ofFn y)

def Achievable (r : ℝ) : Prop := ∃ W : ℕ → ℕ, ExactClock W ∧ ∃ C : ℝ, 0 < C ∧
  ∀ᶠ n in atTop, (W n : ℝ) ≤ C * n * logScale n ^ r

theorem optimal_exponent_of_weakETH (weak : WeakETH) :
    IsGLB {r | Achievable r} (1 / 2 : ℝ) := by
  sorry

end MultitapeWeakETH
end OAI.Computability

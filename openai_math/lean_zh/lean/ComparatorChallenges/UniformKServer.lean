import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

   

                                                                               

  
namespace UniformKServer

structure RationalMetric (n : ℕ) where
  distance : Fin n → Fin n → ℚ
  nonneg : ∀ x y, 0 ≤ distance x y
  eq_zero : ∀ x y, distance x y = 0 ↔ x = y
  symm : ∀ x y, distance x y = distance y x
  triangle : ∀ x y z, distance x z ≤ distance x y + distance y z

abbrev Configuration (n k : ℕ) := Fin k → Fin n
abbrev History (n k : ℕ) := List (Fin n × Fin k)

def serve {n k : ℕ} (s : Configuration n k) (r : Fin n) (j : Fin k) :
    Configuration n k := Function.update s j r

def costAlong {n k : ℕ} (d : RationalMetric n) :
    Configuration n k → History n k → ℝ
  | _, [] => 0
  | s, (r, j) :: h => (d.distance (s j) r : ℝ) + costAlong d (serve s r j) h

/-- 在已知完整请求序列的情况下，所有可能的有限服务者标号选择序列。 -/
noncomputable def offlineCost {n k : ℕ} (d : RationalMetric n) (s : Configuration n k)
    (w : List (Fin n)) : ℝ :=
  sInf {c | ∃ h : History n k, h.map Prod.fst = w ∧ c = costAlong d s h}

inductive HeadMove where
  | left | stay | right
  deriving DecidableEq

structure BitTape where
  left : List (Option Bool)
  head : Option Bool
  right : List (Option Bool)

namespace BitTape

def blank : BitTape := ⟨[], none, []⟩

def ofWord (w : List Bool) : BitTape :=
  match w with
  | [] => blank
  | b :: bs => ⟨[], some b, bs.map some⟩

def shift (T : BitTape) : HeadMove → BitTape
  | .stay => T
  | .left => match T.left with
    | [] => ⟨[], none, T.head :: T.right⟩
    | a :: as => ⟨as, a, T.head :: T.right⟩
  | .right => match T.right with
    | [] => ⟨T.head :: T.left, none, []⟩
    | a :: as => ⟨T.head :: T.left, a, as⟩

end BitTape

structure BitAction (q m : ℕ) where
  control : Fin q
  inputMove : HeadMove
  write : Fin m → Option Bool
  workMove : Fin m → HeadMove
  emit : Option Bool
  yield : Bool

structure BitMachine where
  controls : ℕ
  tapes : ℕ
  start : Fin controls
  transition : Fin controls → Option Bool → (Fin tapes → Option Bool) →
    Bool → BitAction controls tapes

structure MachineState (M : BitMachine) where
  control : Fin M.controls
  input : BitTape
  work : Fin M.tapes → BitTape
  outputRev : List Bool
  yielded : Bool

namespace BitMachine

def initial (M : BitMachine) (input : List Bool) : MachineState M :=
  ⟨M.start, BitTape.ofWord input, fun _ => BitTape.blank, [], false⟩

def step (M : BitMachine) (s : MachineState M) (coin : Bool) : MachineState M :=
  if s.yielded then s else
  let a := M.transition s.control s.input.head (fun i => (s.work i).head) coin
  { control := a.control
    input := s.input.shift a.inputMove
    work := fun i => ({s.work i with head := a.write i}).shift (a.workMove i)
    outputRev := match a.emit with
      | none => s.outputRev
      | some b => b :: s.outputRev
    yielded := a.yield }

def run (M : BitMachine) (s : MachineState M) (coins : List Bool) : MachineState M :=
  coins.foldl M.step s

/-- 在请求的分界处，只刷新输入输出接口。
    工作带和控制器保留全部内部状态。 -/
def install (M : BitMachine) (s : MachineState M) (input : List Bool) : MachineState M :=
  {s with input := BitTape.ofWord input, outputRev := [], yielded := false}

end BitMachine

/-- 自定界二进制编码依次由 ℓ 个一、一个零以及从低位到高位排列的 ℓ 个比特组成。
    由此固定一种标准的二进制编码，避免把非一致的
    建议串作为输入的一部分。 -/
def natCode (a : ℕ) : List Bool :=
  List.replicate a.bits.length true ++ [false] ++ a.bits

def rationalCode (a : ℚ) : List Bool :=
  (a.num < 0) :: (natCode a.num.natAbs ++ natCode a.den)

def instanceCode {n k : ℕ} (d : RationalMetric n) (s : Configuration n k) : List Bool :=
  natCode n ++ natCode k ++
    (List.ofFn fun x : Fin n =>
      (List.ofFn fun y : Fin n => rationalCode (d.distance x y)).flatten).flatten ++
    (List.ofFn fun j : Fin k => natCode ((s j).val + 1)).flatten

def bitValue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitValue bs

def outputValue {M : BitMachine} (s : MachineState M) : ℕ :=
  bitValue s.outputRev.reverse

/-- 一个起支配作用的多项式。对在自然数输入上非负的任一固定多项式，
    适当增大 c 和 e 后，就能用这种形式的多项式控制它。 -/
def polynomialBudget (c e x : ℕ) : ℕ := c * (x + 1)^e

def requestBudget (c e L t : ℕ) : ℕ :=
  polynomialBudget c e (L + Nat.clog 2 (t + 1))

def boot {n k : ℕ} (M : BitMachine) (c e : ℕ)
    (d : RationalMetric n) (s : Configuration n k) : MachineState M :=
  M.run (M.initial (instanceCode d s))
    (List.replicate (polynomialBudget c e (instanceCode d s).length) false)

def requestStep {n : ℕ} (M : BitMachine) (c e L t : ℕ)
    (s : MachineState M) (r : Fin n)
    (coins : Fin (requestBudget c e L t) → Bool) : MachineState M :=
  M.run (M.install s (natCode (r.val + 1))) (List.ofFn coins)

/-- 可达性涵盖每种二元选择，不能只考虑概率为一的某个集合。
    指标记录已服务的请求数。 -/
inductive Reachable {n k : ℕ} (M : BitMachine) (c e : ℕ)
    (d : RationalMetric n) (s : Configuration n k) : ℕ → MachineState M → Prop
  | boot : Reachable M c e d s 0 (boot M c e d s)
  | next {t z} : Reachable M c e d s t z → (r : Fin n) →
      (bits : Fin (requestBudget c e (instanceCode d s).length (t+1)) → Bool) →
      Reachable M c e d s (t+1)
        (requestStep M c e (instanceCode d s).length (t+1) z r bits)

/-- 取模使得即使对未成功的机器，语义递归仍处处有定义。
    主命题另行要求在*每个*可达的结果下，输出都必须 < k，
    因而无效输出既不会被接受，也不会被悄然修正。 -/
def selectedLabel {M : BitMachine} {k : ℕ} (hk : 0 < k) (s : MachineState M) : Fin k :=
  ⟨outputValue s % k, Nat.mod_lt _ hk⟩

noncomputable def machineExpectedCost {n k : ℕ} (M : BitMachine) (c e L : ℕ)
    (d : RationalMetric n) (hk : 0 < k) :
    ℕ → MachineState M → Configuration n k → List (Fin n) → ℝ
  | _, _, _, [] => 0
  | t, z, s, r :: w =>
      let B := requestBudget c e L (t+1)
      (∑ bits : Fin B → Bool,
        let z' := requestStep M c e L (t+1) z r bits
        let j := selectedLabel hk z'
        (d.distance (s j) r : ℝ) +
          machineExpectedCost M c e L d hk (t+1) z' (serve s r j) w) / (2 : ℝ)^B

/-- 显式比特模型下完整的一致性主目标，这里仅作定义，
    不作为定理或假设。机器的每次转移都是比特操作。装入
    标准输入以及读取和擦除输出仅增加 O(L + budget) 次
    计入代价的比特操作，故可由同一个更大的多项式吸收。
    对原文中的构造，只需一次确定性启动。 -/
def UniformAlgorithmClaim : Prop :=
  ∃ (M : BitMachine) (c e : ℕ) (C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k < n)
      (d : RationalMetric n) (s : Configuration n k),
      let L := (instanceCode d s).length
      (boot M c e d s).yielded = true ∧
      (∀ (t : ℕ) (z : MachineState M), Reachable M c e d s t z →
        ∀ (r : Fin n) (bits : Fin (requestBudget c e L (t+1)) → Bool),
          let z' := requestStep M c e L (t+1) z r bits
          z'.yielded = true ∧ outputValue z' < k) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ w : List (Fin n),
        machineExpectedCost M c e L d (by omega) 0 (boot M c e d s) s w ≤
          C * (Real.log (k + 1))^2 * offlineCost d s w + B)

/-- 同一台一致随机化比特机的期望移动代价具有对数平方级的界，
且处理每个请求的比特操作次数有一致的多项式上界。 -/
theorem uniform_squared_logarithmic_main : UniformAlgorithmClaim := by
  sorry

end UniformKServer

end OAI

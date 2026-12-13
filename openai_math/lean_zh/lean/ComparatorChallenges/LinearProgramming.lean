import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! 在分设标量和地址寄存器的有限随机存取机（RAM）上以强多项式时间求解有理线性规划。 -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace RAM

variable {K : Type*}

inductive Instr where
  | const (dst : Nat) (q : ℚ)
  | copy (dst src : Nat)
  | add (dst left right : Nat)
  | sub (dst left right : Nat)
  | mul (dst left right : Nat)
  | div (dst left right : Nat)
  | load (dst addr : Nat)
  | store (addr src : Nat)
  | addrConst (dst n : Nat)
  | addrCopy (dst src : Nat)
  | incr (dst src : Nat)
  | decr (dst src : Nat)
  | addrLoad (dst addr : Nat)
  | addrStore (addr src : Nat)
  | branchLT (left right yes no : Nat)
  | branchAddrLT (left right yes no : Nat)
  | jump (target : Nat)
  | halt (tag : Nat)

abbrev Program := List Instr

structure State (K : Type*) where
  pc : Nat
  data : Nat → K
  index : Nat → Nat
  output : Option Nat

def start [Zero K] (dims : List Nat) (input : List K) : State K where
  pc := 0
  data i := input[i]?.getD 0
  index i := dims[i]?.getD 0
  output := none

def State.putData (s : State K) (dst : Nat) (x : K) : State K :=
  { s with pc := s.pc + 1, data := Function.update s.data dst x }

def State.putIndex (s : State K) (dst x : Nat) : State K :=
  { s with pc := s.pc + 1, index := Function.update s.index dst x }

/-- 指令分派器。跳转目标和直接寻址的寄存器编号写在固定程序中。
间接地址只从地址寄存器组读取。 -/
def execInstr [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i : Instr) (s : State K) : Option (State K) :=
  match i with
  | .const d q => some (s.putData d (q : K))
  | .copy d a => some (s.putData d (s.data a))
  | .add d a b => some (s.putData d (s.data a + s.data b))
  | .sub d a b => some (s.putData d (s.data a - s.data b))
  | .mul d a b => some (s.putData d (s.data a * s.data b))
  | .div d a b => if s.data b = 0 then none else some (s.putData d (s.data a / s.data b))
  | .load d a => some (s.putData d (s.data (s.index a)))
  | .store a d => some (s.putData (s.index a) (s.data d))
  | .addrConst d n => some (s.putIndex d n)
  | .addrCopy d a => some (s.putIndex d (s.index a))
  | .incr d a => some (s.putIndex d (s.index a + 1))
  | .decr d a => some (s.putIndex d (s.index a - 1))
  | .addrLoad d a => some (s.putIndex d (s.index (s.index a)))
  | .addrStore a d => some (s.putIndex (s.index a) (s.index d))
  | .branchLT a b yes no => some { s with pc := if s.data a < s.data b then yes else no }
  | .branchAddrLT a b yes no => some { s with pc := if s.index a < s.index b then yes else no }
  | .jump target => some { s with pc := target }
  | .halt tag => some { s with output := some tag }

/-- 机器已停机、指令地址无效或除数为零时，均无后继状态。 -/
def step [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (s : State K) : Option (State K) :=
  match s.output, p[s.pc]? with
  | none, some i => execInstr i s
  | _, _ => none

/-- 恰好执行 `k` 条指令所经历的所有状态，包括初始和最终的寄存器组内容。 -/
def Trace [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (s : State K) (k : Nat) (t : Fin (k + 1) → State K) : Prop :=
  t 0 = s ∧ ∀ i : Fin k, step p (t i.castSucc) = some (t i.succ)

/-- 以整数表示输入规模时的多项式上界。 -/
def polyBound (c e n : Nat) : Nat := c * (n + 1) ^ e

/-- 在有理数的规范既约表示中，符号占一位，
分子和分母各至少占一位。 -/
def ratBits (q : ℚ) : Nat := 3 + q.num.natAbs.log2 + q.den.log2

def totalBits (xs : List ℚ) : Nat := (xs.map ratBits).sum

def scalarBound (B : Nat) (s : State ℚ) : Prop := ∀ j, ratBits (s.data j) ≤ B

end RAM
end LinearProgramming
end Optimization
end OAI

namespace OAI
namespace Optimization
namespace LinearProgramming

variable {K : Type*}

open RAM Matrix

/-- 标量输入带依次存放按行排列的 `A` 和 `b`。两个维数分别存入编号为零和一的
地址寄存器。其余寄存器的初值均为零。 -/
def lpInput {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : List K :=
  (List.ofFn fun i => List.ofFn (A i)).flatten ++ List.ofFn b

def readVector (s : State K) (offset n : Nat) : Fin n → K := fun i => s.data (offset + i.val)

def Feasible [Field K] [LinearOrder K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (x : Fin d → K) : Prop := A *ᵥ x ≤ b

def Certificate [Field K] [LinearOrder K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b y : Fin m → K) : Prop :=
  0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 ∧
    (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1

/-- 标记 0 返回原问题的一个点，标记 1 返回一个稀疏的 Farkas 乘子。 -/
def FeasibilityOutput [Field K] [LinearOrder K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (s : State K) : Prop :=
  (s.output = some 0 ∧ Feasible A b (readVector s 0 d)) ∨
  (s.output = some 1 ∧ Certificate A b (readVector s 0 m))

/-- 标记 0 返回稀疏的不可行性证书，标记 1 返回原问题的一个点、对偶乘子和共同的目标值，
标记 2 返回一个可行基点和一条归一化射线。 -/
def OptimizationOutput {m d : Nat} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (c : Fin d → ℚ) (s : State ℚ) : Prop :=
  let x := readVector s 0 d
  let y := readVector s d m
  let value := s.data (d + m)
  let v := readVector s d d
  (s.output = some 0 ∧ Certificate A b (readVector s 0 m)) ∨
  (s.output = some 1 ∧ Feasible A b x ∧ 0 ≤ y ∧ A.transpose *ᵥ y = c ∧
    c ⬝ᵥ x = value ∧ b ⬝ᵥ y = value ∧ ∀ z, Feasible A b z → c ⬝ᵥ z ≤ value) ∨
  (s.output = some 2 ∧ Feasible A b x ∧ A *ᵥ v ≤ 0 ∧ c ⬝ᵥ v = 1)

/-- 先选定四个常数和程序，再给定两个维数及全部输入值。 -/
def StronglyPolynomialFeasibility : Prop :=
  ∃ (p : Program) (c e bC bE : Nat), ∀ (m d : Nat), 0 < m → 0 < d →
    ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
      Trace p (start [m, d] (lpInput A b)) k t ∧ k ≤ polyBound c e (m + d) ∧
      (∀ i, scalarBound (polyBound bC bE (totalBits (lpInput A b))) (t i)) ∧
      FeasibilityOutput A b (t (Fin.last k))

/-- 同一个程序适用于所有有理优化实例。
第 2 节另行给出的归约对可行性判定的调用次数给出了上界。 -/
def StronglyPolynomialOptimization : Prop :=
  ∃ (p : Program) (c e bC bE : Nat), ∀ (m d : Nat), 0 < m → 0 < d →
    ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (obj : Fin d → ℚ),
    let input := lpInput A b ++ List.ofFn obj
    ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
      Trace p (start [m, d] input) k t ∧ k ≤ polyBound c e (m + d) ∧
      (∀ i, scalarBound (polyBound bC bE (totalBits input)) (t i)) ∧
      OptimizationOutput A b obj (t (Fin.last k))

/-- 在关于维数的多项式步数内运行，给出可行点或稀疏的 Farkas 乘子。 -/
theorem strongly_polynomial_feasibility : StronglyPolynomialFeasibility := by sorry

/-- 在关于维数的多项式步数内运行，给出不可行性、最优解或无界性的证明。 -/
theorem strongly_polynomial_optimization : StronglyPolynomialOptimization := by sorry

end LinearProgramming
end Optimization
end OAI

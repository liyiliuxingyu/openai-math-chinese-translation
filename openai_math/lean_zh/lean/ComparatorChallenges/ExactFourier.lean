import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
精确计算离散傅里叶变换的标量电路。
不限制预先选定的复系数、值的复用、存储量或条件数。
-/

namespace ExactFourier

/-- 一个计入代价的标量门，只能引用已有的值。 -/
inductive Gate (w : ℕ) where
  | add (i j : Fin w)
  | sub (i j : Fin w)
  | scale (c : ℂ) (i : Fin w)

def Gate.eval {w : ℕ} (v : Fin w → ℂ) : Gate w → ℂ
  | .add i j => v i + v j
  | .sub i j => v i - v j
  | .scale c i => c * v i

/-- 按拓扑序排列的标量运算有向无环图。已有的值在使用后依然可用。 -/
inductive Program (n : ℕ) : ℕ → Type where
  | nil : Program n 0
  | step {k : ℕ} (p : Program n k) (g : Gate (n + 1 + k)) : Program n (k + 1)

def Program.eval {n : ℕ} : {k : ℕ} → Program n k → (Fin n → ℂ) →
    (Fin (n + 1 + k) → ℂ)
  | 0, .nil, x => Fin.snoc x 0
  | _ + 1, .step p g, x =>
      let v := p.eval x
      Fin.snoc v (g.eval v)

/-- 输出端直接指定已有的值，因此置换及任意扇出均不计代价。 -/
structure Circuit (n : ℕ) where
  size : ℕ
  program : Program n size
  outputs : Fin n → Fin (n + 1 + size)

def Circuit.eval {n : ℕ} (C : Circuit n) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => C.program.eval x (C.outputs i)

noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
noncomputable def fourierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun j k => zeta n ^ (j.val * k.val)

def Circuit.Computes {n : ℕ} (C : Circuit n) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x, C.eval x = A.mulVec x

/-- 原文定理 `thm:main` 的精确量化表述。 -/
def MainStatement : Prop :=
  ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, 2 ≤ N₀ → ∃ n : ℕ, N₀ ≤ n ∧
    ∃ C : Circuit n, C.Computes (fourierMatrix n) ∧
      (C.size : ℝ) < c * (n : ℝ) * Real.logb 2 (n : ℝ)

theorem main_theorem : MainStatement := by
  sorry

end ExactFourier

namespace LinearAlgebra.FiniteFourier

/-- 以先前已有的两条连线为输入的二输入线性门。 -/
structure BinaryGate (K W : Type*) where
  left : W
  right : W
  leftCoeff : K
  rightCoeff : K

def BinaryGate.eval {K W : Type*} [Semiring K] (g : BinaryGate K W) (v : W → K) : K :=
  g.leftCoeff * v g.left + g.rightCoeff * v g.right

/-- 输出端可选取一条连线并对其值作数乘，也可输出零。 -/
inductive Readout (K W : Type*) where
  | zero
  | scaled (coeff : K) (wire : W)

def Readout.eval {K W : Type*} [Semiring K] (z : Readout K W) (v : W → K) : K :=
  match z with
  | .zero => 0
  | .scaled c w => c * v w

/-- 恰含所示个数的二输入门的直线程序。 -/
inductive Program (K I : Type*) : ℕ → Type _ where
  | nil : Program K I 0
  | step {r : ℕ} (p : Program K I r) (g : BinaryGate K (I ⊕ Fin r)) : Program K I (r + 1)

namespace Program

variable {K I : Type*} [Semiring K]

/-- 对各寄存器中存储的内容求值，最新的值存放在第零号寄存器中。 -/
def value : {r : ℕ} → Program K I r → (I → K) → Fin r → K
  | _, .nil, _ => Fin.elim0
  | _, .step p g, x => Fin.cases (g.eval (Sum.elim x (p.value x))) (p.value x)

end Program

/-- 一个程序及其输出读取方式。 -/
structure Circuit (K I O : Type*) (s : ℕ) where
  program : Program K I s
  output : O → Readout K (I ⊕ Fin s)

namespace Circuit

variable {K I O : Type*} [Semiring K] {s : ℕ}

def eval (p : Circuit K I O s) (x : I → K) (o : O) : K :=
  (p.output o).eval (Sum.elim x (p.program.value x))

noncomputable def matrix (p : Circuit K I O s) : Matrix O I K := by
  classical
  exact fun o i => p.eval (Pi.single i 1) o

end Circuit

/-- 用不超过给定数量的门精确实现。 -/
def RealizableAtMost {K I O : Type*} [Semiring K] (M : Matrix O I K) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ p : Circuit K I O s, p.matrix = M

section
variable {K I O : Type*} [Semiring K]

/-- 计算给定矩阵对向量的作用所需的最少二输入线性门数。 -/
noncomputable def complexity [Fintype I] [Fintype O] (M : Matrix O I K) : ℕ :=
  sInf {n | RealizableAtMost M n}
end

section FeedbackModel

open Matrix
noncomputable section

/-- 带反馈的二输入线性系统，输入以 `I` 为指标，输出以 `O` 为指标，
并有 `s` 个联立的状态方程。 -/
structure Feedback (K I O : Type*) (s : ℕ) where
  equation : Fin s → BinaryGate K (I ⊕ Fin s)
  output : O → Readout K (I ⊕ Fin s)

namespace Feedback

variable {K I O : Type*} [Field K] {s : ℕ}

/-- 二输入方程的系数行。若两条输入连线来自同一源，
则将相应的系数相加。 -/
def gateRow {W : Type*} (g : BinaryGate K W) : W → K := by
  classical
  exact Pi.single g.left g.leftCoeff + Pi.single g.right g.rightCoeff

/-- 每个输出端取零，或读取一个源的加权值。 -/
def readRow {W : Type*} (g : Readout K W) : W → K := by
  classical
  exact g.casesOn 0 (fun c w => Pi.single w c)

variable (F : Feedback K I O s)

/-- 状态 `i` 的方程中状态 `j` 的系数。 -/
def stateMatrix : Matrix (Fin s) (Fin s) K := fun i j => gateRow (F.equation i) (.inr j)

/-- 状态 `i` 的方程中输入 `j` 的系数。 -/
def inputMatrix : Matrix (Fin s) I K := fun i j => gateRow (F.equation i) (.inl j)

/-- 从状态读取输出。 -/
def readState : Matrix O (Fin s) K := fun o j => readRow (F.output o) (.inr j)

/-- 直接从输入读取输出。 -/
def readInput : Matrix O I K := fun o j => readRow (F.output o) (.inl j)

/-- 用行列式表述的唯一可解性。 -/
def Regular : Prop := (1 - F.stateMatrix).det ≠ 0

/-- 延迟为一时的输入输出矩阵。
其电路语义适用于正则系统。 -/
def matrix : Matrix O I K :=
  F.readInput + F.readState * (1 - F.stateMatrix)⁻¹ * F.inputMatrix

/-- 可由这个特定的正则反馈系统实现。 -/
def Realizes (M : Matrix O I K) : Prop := F.Regular ∧ F.matrix = M

end Feedback
end
end FeedbackModel

section Border
variable {K L I O : Type*} [Field K] [Field L] {s : ℕ}

/-- 状态数不超过指定上界的正则反馈系统所实现的矩阵。 -/
def FeedbackAtMost (M : Matrix O I K) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ F : Feedback K I O s, F.Realizes M

/-- 经标量扩张后的矩阵属于至多有 `S` 个状态的正则二输入反馈系统
所实现的矩阵集合的 Zariski 闭包。 -/
def GeometricBorderAtMost (M : Matrix O I K) (S : ℕ) : Prop :=
  ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ A : Matrix O I (AlgebraicClosure K), FeedbackAtMost A S →
      MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

end Border

section Transform
/-- 以加法记号表示的群上的乘法特征标。 -/
abbrev Character (G K : Type*) [AddCommGroup G] [Field K] := Multiplicative G →* Kˣ

variable (G K : Type*) [AddCommGroup G] [Field K]

/-- 按正号特征标约定定义的傅里叶矩阵。 -/
def fourierMatrix : Matrix (Character G K) G K :=
  Matrix.of fun χ g => (χ (Multiplicative.ofAdd g) : K)

variable [Fintype G]

/-- 群的阶在域中可逆，且域中包含一个阶等于群的指数的本原单位根。 -/
def Admissible : Prop :=
  (Fintype.card G : K) ≠ 0 ∧ ∃ ζ : K, IsPrimitiveRoot ζ (AddMonoid.exponent G)

attribute [local instance 10000] instIsDomain in
noncomputable instance characterFintype : Fintype (Character G K) := Fintype.ofFinite _

/-- 逆傅里叶矩阵的元素为特征标在群元素的负元处的值乘以 `1/|G|`。 -/
def inverseFourierMatrix : Matrix G (Character G K) K :=
  Matrix.of fun g χ => (Fintype.card G : K)⁻¹ * (χ (Multiplicative.ofAdd (-g)) : K)

end Transform

universe u v

/-- 定理 1.1，正变换和逆变换均包括几何边界意义下的反馈系统。
所有群阶、所有群和所有容许域共用同一个下界常数，
而上界常数只依赖于正的松弛量。 -/
def FourierComplexityTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type u) (K : Type v) [AddCommGroup G] [Fintype G] [Field K],
      Admissible G K → 2 ≤ Fintype.card G →
      let N : ℝ := Fintype.card G
      let lower := c * N * Real.sqrt (Real.logb (2 : ℕ) N)
      let upper := C * N * (1 + Real.logb (2 : ℕ) N) ^ ((1 : ℝ) / (2 : ℕ) + ε)
      (lower ≤ complexity (fourierMatrix G K) ∧ (complexity (fourierMatrix G K) : ℝ) ≤ upper) ∧
      (lower ≤ complexity (inverseFourierMatrix G K) ∧
        (complexity (inverseFourierMatrix G K) : ℝ) ≤ upper) ∧
      ∀ S : ℕ, (GeometricBorderAtMost (fourierMatrix G K) S ∨
        GeometricBorderAtMost (inverseFourierMatrix G K) S) → lower ≤ S

theorem fourierComplexity : FourierComplexityTheorem.{u,v} := by
  sorry

noncomputable section

/-- 公共分裂域上按任意坐标表示的一个 `n` 阶变换。 -/
structure FourierBlock (K : Type v) [Field K] (n : ℕ) where
  G : Type u
  [group : AddCommGroup G]
  [finiteGroup : Fintype G]
  admissible : Admissible G K
  points : Fin n ≃ G
  frequencies : Fin n ≃ Character G K
  inverse : Bool

attribute [instance] FourierBlock.group FourierBlock.finiteGroup

variable {K : Type v} [Field K] {n J : ℕ}

/-- 在给定坐标下选取的正变换或归一化逆变换。 -/
def FourierBlock.matrix (B : FourierBlock K n) : Matrix (Fin n) (Fin n) K :=
  if B.inverse then
    Matrix.reindex B.points.symm B.frequencies.symm (inverseFourierMatrix B.G K)
  else
    Matrix.reindex B.frequencies.symm B.points.symm (fourierMatrix B.G K)

/-- 所选变换的直和。电路中的门可混合使用批次内所有指标的数据。 -/
def batchMatrix (B : Fin J → FourierBlock K n) : Matrix (Fin n × Fin J) (Fin n × Fin J) K :=
  Matrix.blockDiagonal (fun j => (B j).matrix)

/-- 整个传递矩阵的非零元素个数，包括跨块的元素。 -/
def matrixEntryCount {I O F : Type*} [Fintype I] [Fintype O] [Zero F] (Z : Matrix O I F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun ij : O × I => Z ij.1 ij.2 ≠ 0)).card

/-- 反馈传递矩阵、秩受限的误差与逐项稀疏的误差三者之和的联合 Zariski 闭包。
两种误差均可作用于整个矩阵，包括批次内不同指标之间的交叉项。 -/
def JointErrorBorderAtMost {I O : Type*} [Fintype I] [Fintype O]
    (M : Matrix O I K) (S : ℕ) (rankBudget supportBudget : ℝ) : Prop := by
  classical
  exact ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ A B Z : Matrix O I (AlgebraicClosure K), FeedbackAtMost A S →
      (B.rank : ℝ) ≤ rankBudget →
      (matrixEntryCount Z : ℝ) ≤ supportBudget →
      MvPolynomial.eval (fun ij => (A + B + Z) ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

end

/-- 联合鲁棒性命题，含精确无环电路的上界和下界估计。 -/
def BatchedFourierComplexityTheorem : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
    ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → 2 ≤ n →
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb (2 : ℕ) n)
      let T := batchMatrix B
      (c * h * l ≤ complexity T ∧
        (complexity T : ℝ) ≤
          C * h * (1 + Real.logb (2 : ℕ) n) ^ ((1 : ℝ) / (2 : ℕ) + ε)) ∧
      ∀ S : ℕ, JointErrorBorderAtMost T S (β * h) (η * h * (↑(2 : ℕ) : ℝ) ^ (l / (8 : ℕ))) →
        c * h * l ≤ S

/-- 定理 1.1。同一个正的下界常数和同一组误差比例
适用于所有容许域、群阶、批量大小和变换方向。 -/
theorem batchedFourierComplexity : BatchedFourierComplexityTheorem.{u,v} := by
  sorry

end LinearAlgebra.FiniteFourier

end OAI

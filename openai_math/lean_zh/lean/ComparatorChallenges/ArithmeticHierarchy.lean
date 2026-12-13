import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 非一致算术复杂性类之间的严格包含关系 -/

namespace OAI

namespace Computability.VPVNP.Valiant.Project

open scoped Classical

/-- 由 `s` 个二输入门组成的门表计算 `p`。变量和标量不计代价，
输出端及后续的门均可重复使用先前已得到的任意值。 -/
def Computes {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ v : Fin s → MvPolynomial σ F,
    let available (k : ℕ) (x : MvPolynomial σ F) :=
      (∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x
    available s p ∧ ∀ i : Fin s, ∃ a b, available i.val a ∧ available i.val b ∧
      (v i = a + b ∨ v i = a - b ∨ v i = a * b)

/-- 对所有充分大的指标一致成立的多项式界。 -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

/-- 多项式族在每个指标处都可有各自的有限类型，作为不定元的索引类型。 -/
abbrev Family (F : Type*) [Field F] (σ : ℕ → Type) := (n : ℕ) → MvPolynomial (σ n) F

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- 变量个数和总次数随指标的增长至多为多项式量级。 -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

/-- VP 由可用多项式规模的精确电路计算的多项式族组成。 -/
def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, Computes (s n) (p n)

/-- 对 VP 验证器的见证变量遍取所有布尔赋值并求和，得到一个 VNP 族。 -/
def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n)) (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧ ∀ n,
      p n = ∑ y : W n → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0))) (g n)

end Computability.VPVNP.Valiant.Project

namespace Computability.VPVNP

def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- 一列 `F` 上的形式多项式，其变量的索引类型 `σ n`
可随指标 `n` 而变化。 -/
abbrev Family (F : Type*) [CommSemiring F] (σ : ℕ → Type) :=
  (n : ℕ) → MvPolynomial (σ n) F

/-- 族中各个多项式的变量个数和总次数
均以族指标的多项式为上界。 -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

end Computability.VPVNP

namespace MatrixMultiplication.Arithmetic

inductive Expression (F Input : Type*) where
  | constant : F → Expression F Input
  | input : Input → Expression F Input
  | add : Expression F Input → Expression F Input → Expression F Input
  | sub : Expression F Input → Expression F Input → Expression F Input
  | mul : Expression F Input → Expression F Input → Expression F Input

namespace Expression

variable {F Input : Type*}

def cost : Expression F Input → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add e f => e.cost + f.cost + 1
  | .sub e f => e.cost + f.cost + 1
  | .mul e f => e.cost + f.cost + 1

end Expression
end MatrixMultiplication.Arithmetic

namespace LinearAlgebra.SpectralBooks

open MatrixMultiplication.Arithmetic MvPolynomial
noncomputable section

variable {F I : Type*} [Field F]

def expressionPolynomial : Expression F I → MvPolynomial I F
  | .constant z => C z
  | .input i => X i
  | .add e f => expressionPolynomial e + expressionPolynomial f
  | .sub e f => expressionPolynomial e - expressionPolynomial f
  | .mul e f => expressionPolynomial e * expressionPolynomial f

end
end LinearAlgebra.SpectralBooks

namespace Hierarchy
universe u
open scoped BigOperators
noncomputable section

abbrev Formula (F : Type u) (σ : Type) := MatrixMultiplication.Arithmetic.Expression F σ

/-- 表达式树所计算的形式多项式。 -/
abbrev Formula.polynomial {F : Type*} {σ : Type} [Field F] (f : Formula F σ) : MvPolynomial σ F :=
  LinearAlgebra.SpectralBooks.expressionPolynomial f

/-- 仿射线性边标号中彼此独立的标量系数。 -/
structure Affine (F : Type u) (σ : Type) where
  constant : F
  coeff : σ → F

namespace Affine
variable {F : Type*} {σ : Type} [CommSemiring F]

def polynomial [Fintype σ] (l : Affine F σ) : MvPolynomial σ F :=
  MvPolynomial.C l.constant + ∑ i, MvPolynomial.C (l.coeff i) * MvPolynomial.X i

end Affine

/-- 按拓扑序排列的有向无环图。新添的行若无入边，其值为零。 -/
inductive Rows (F : Type u) (σ : Type) : ℕ → Type u where
  | source : Rows F σ 1
  | snoc {n : ℕ} (prev : Rows F σ n) (edges : List (Fin n × Affine F σ)) : Rows F σ (n + 1)

namespace Rows
variable {F : Type*} {σ : Type}

def edgeCount : {n : ℕ} → Rows F σ n → ℕ
  | _, .source => 0
  | _, .snoc prev edges => prev.edgeCount + edges.length

def values [CommSemiring F] [Fintype σ] : {n : ℕ} → Rows F σ n → Fin n → MvPolynomial σ F
  | _, .source => fun _ => 1
  | _, .snoc prev edges =>
      Fin.lastCases ((edges.map (fun e => prev.values e.1 * e.2.polynomial)).sum) prev.values

end Rows

/-- 按拓扑序排列且指定了汇点的有限分支程序。 -/
structure ABP (F : Type u) (σ : Type) where
  vertices : ℕ
  rows : Rows F σ vertices
  sink : Fin vertices

def ABP.size {F : Type*} {σ : Type} (g : ABP F σ) : ℕ := g.vertices + g.rows.edgeCount

def ABP.polynomial {F : Type*} {σ : Type} [CommSemiring F] [Fintype σ] (g : ABP F σ) : MvPolynomial σ F :=
  g.rows.values g.sink

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- 计算多项式族各项的多项式规模公式。 -/
def IsVF (p : Computability.VPVNP.Family F σ) : Prop :=
  Computability.VPVNP.PFamily p ∧ ∃ f : ∀ n, Formula F (σ n),
    (∀ n, (f n).polynomial = p n) ∧ Computability.VPVNP.PolynomiallyBounded (fun n => (f n).cost)

/-- 计算多项式族各项的多项式规模仿射分支程序。 -/
def IsVBP (p : Computability.VPVNP.Family F σ) : Prop :=
  Computability.VPVNP.PFamily p ∧ ∃ g : ∀ n, ABP F (σ n),
    (∀ n, (g n).polynomial = p n) ∧ Computability.VPVNP.PolynomiallyBounded (fun n => (g n).size)

end
end Hierarchy


namespace Hierarchy

/-- 变量集可随族指标而变化。下面定义四个复杂性类的谓词
对变量个数、次数和计算规模都施加了多项式上界。 -/
structure PolynomialFamily (F : Type*) [Field F] where
  varsAt : ℕ → Type
  finiteVariables : ∀ n, Fintype (varsAt n)
  polynomials : Computability.VPVNP.Family F varsAt

attribute [instance] PolynomialFamily.finiteVariables

def VF (F : Type*) [Field F] : Set (PolynomialFamily F) := {p | IsVF p.polynomials}

def VBP (F : Type*) [Field F] : Set (PolynomialFamily F) := {p | IsVBP p.polynomials}

end Hierarchy
end OAI

namespace OAI
namespace Hierarchy
namespace Valiant

open Computability.VPVNP.Valiant.Project

/-- 由多项式规模的精确电路计算的多项式族。 -/
def VP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | IsVP p.polynomials}

/-- 对 VP 验证器作布尔求和得到的多项式族。 -/
def VNP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | IsVNP p.polynomials}

/-- 在同一个域上，每对相邻的算术复杂性类都严格分离。 -/
theorem strict_inclusions (F : Type*) [Field F] :
    VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F := by
  sorry

end Valiant
end Hierarchy
end OAI

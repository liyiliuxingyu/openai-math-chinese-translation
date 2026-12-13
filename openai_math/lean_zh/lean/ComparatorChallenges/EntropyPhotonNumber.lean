import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

open scoped BigOperators ComplexConjugate

namespace EntropyPhotonNumber

/-- `n` 个玻色模式的粒子数基指标。 -/
abbrev NumberIndex (n : ℕ) := Fin n → ℕ

/-- 完整的、未经截断的玻色 Fock 空间 `ℓ²(ℕⁿ, ℂ)`。 -/
abbrev Fock (n : ℕ) := lp (fun _ : NumberIndex n => ℂ) 2

/-- 一个粒子数基向量。 -/
def numberKet {n : ℕ} (k : NumberIndex n) : Fock n := lp.single 2 k 1

/-- 算子在粒子数基下的矩阵元。 -/
def entry {n : ℕ} (T : Fock n →L[ℂ] Fock n) (k l : NumberIndex n) : ℂ :=
  inner ℂ (numberKet k) (T (numberKet l))

/-- 迹为一的正算子。对于这个 Hilbert 空间上的有界正算子，
对角元可和是其属于迹类的判据。
`HasSum ... 1` 同时包含可和性与归一化条件。 -/
structure State (n : ℕ) where
  op : Fock n →L[ℂ] Fock n
  positive : op.IsPositive
  trace_one : HasSum (fun k => (entry op k k).re) 1

/-- 粒子数基向量中量子的总数。 -/
def totalNumber {n : ℕ} (k : NumberIndex n) : ℕ := ∑ j, k j

/-- 恰好要求非负粒子数算子的期望有限。 -/
def FiniteEnergy {n : ℕ} (ρ : State n) : Prop :=
  Summable (fun k => (totalNumber k : ℝ) * (entry ρ.op k k).re)

/-- `−Tr ρ log ρ`，使用 `−t log t` 在零点处的连续延拓
以及正算子 `ρ` 的连续函数演算。 -/
def entropy {n : ℕ} (ρ : State n) : ℝ :=
  ∑' k, (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) ρ.op) k k).re

/-- 每个模式的热熵，约定 `0 log 0 = 0`。 -/
def g (t : ℝ) : ℝ := (t + 1) * Real.log (t + 1) - t * Real.log t

/-- 递增函数 `g : [0,∞) → [0,∞)` 的反函数，由达到指定水平值的自变量的下确界给出。
主定理只用到它在 `[0,∞)` 上的值。 -/
def gInv (s : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ s ≤ g t}

/-- 粒子数基下的单模式无源分束器系数。它是
`(c†)^k (d†)^e` 在
`(√η c† − √(1−η) d†)^a (√(1−η) c† + √η d†)^b`
展开式中的系数，再乘以归一化粒子数向量所需的阶乘因子。 -/
def oneModeBeamCoefficient (η : ℝ) (k e a b : ℕ) : ℝ :=
  if k + e = a + b then
    Real.sqrt (((k.factorial : ℝ) * e.factorial) / (a.factorial * b.factorial)) *
      ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
        if p + q = k then
          (a.choose p : ℝ) * b.choose q *
            Real.sqrt η ^ p * (-Real.sqrt (1 - η)) ^ (a - p) *
            Real.sqrt (1 - η) ^ q * Real.sqrt η ^ (b - q)
        else 0
  else 0

/-- 对所有模式指标施行相同的无源旋转。 -/
def beamCoefficient {n : ℕ} (η : ℝ) (k e a b : NumberIndex n) : ℝ :=
  ∏ j, oneModeBeamCoefficient η (k j) (e j) (a j) (b j)

/-- 在 `(k,e)` 所属的总粒子数扇区中，第一个输入的粒子数的各种选法。 -/
abbrev SectorSplit {n : ℕ} (k e : NumberIndex n) := ∀ j, Fin (k j + e j + 1)

def splitLeft {n : ℕ} {k e : NumberIndex n} (a : SectorSplit k e) : NumberIndex n :=
  fun j => a j

def splitRight {n : ℕ} {k e : NumberIndex n} (a : SectorSplit k e) : NumberIndex n :=
  fun j => k j + e j - a j

/-- `U(ρA ⊗ ρB)U†` 中对应于一个被舍弃模式粒子数的对角块。
由于无源混合保持每对模式中的总粒子数，求和只涉及有限项。
两个密度矩阵均不受限制，允许其各自内部存在任意纠缠。 -/
def outputBlock {n : ℕ} (η : ℝ) (ρA ρB : State n)
    (k l e : NumberIndex n) : ℂ :=
  ∑ a : SectorSplit k e, ∑ b : SectorSplit l e,
    (beamCoefficient η k e (splitLeft a) (splitRight a) : ℂ) *
      entry ρA.op (splitLeft a) (splitLeft b) *
      entry ρB.op (splitRight a) (splitRight b) *
      (beamCoefficient η l e (splitLeft b) (splitRight b) : ℂ)

/-- 两个独立端口的输入经无源分束器混合后所得的约化态。
正交旋转矩阵的第二行为 `(-√(1−η),√η)`，将该行
变号不影响这一约化态。`HasSum` 记录实际的偏迹，
不使用为可能发散的级数设置的默认值。 -/
def IsBeamSplitterOutput {n : ℕ} (η : ℝ) (ρA ρB ρC : State n) : Prop :=
  ∀ k l, HasSum (outputBlock η ρA ρB k l) (entry ρC.op k l)

/-- 适用于任意有限能量输入、
任意有限正整数个模式的熵光子数不等式。 -/
theorem entropy_photon_number_inequality
    (n : ℕ) (hn : 1 ≤ n) (ρA ρB ρC : State n)
    (hA : FiniteEnergy ρA) (hB : FiniteEnergy ρB)
    (η : ℝ) (hη : η ∈ Set.Icc 0 1)
    (hC : IsBeamSplitterOutput η ρA ρB ρC) :
    η * gInv (entropy ρA / n) + (1 - η) * gInv (entropy ρB / n) ≤
      gInv (entropy ρC / n) := by
  sorry

end EntropyPhotonNumber

end

end OAI

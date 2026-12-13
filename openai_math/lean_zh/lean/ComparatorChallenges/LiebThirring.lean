import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI


/-!
型的定义域为 H¹(R;C)，用一个 L² 函数及其 L² 弱导数
表示。在零测集上改变取值不影响下文任何定义。
`negativeMoment` 是对负特征值按重数求得的广义非负和，
等价地，它是遍历该型的所有有限标准正交弱特征函数族
所取的上确界。这里既不预设该矩有限，
也不预设特征值的个数有限。
-/


noncomputable section
open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
open Matrix

namespace SharpLiebThirring

structure H1 where
  val : ℝ → ℂ
  grad : ℝ → ℂ
  val_memLp : MemLp val 2 volume
  grad_memLp : MemLp grad 2 volume
  weak_derivative : ∀ φ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∫ x : ℝ, val x * deriv φ x) = -(∫ x : ℝ, grad x * φ x)

def l2Pairing (u v : H1) : ℂ := ∫ x : ℝ, star (u.val x) * v.val x

/-- -d²/dx² - W 的极化型，定义域恰为 H¹。 -/
def schrodingerForm (W : ℝ → ℝ) (u v : H1) : ℂ :=
  (∫ x : ℝ, star (u.grad x) * v.grad x) -
    ∫ x : ℝ, (W x : ℂ) * star (u.val x) * v.val x

/-- 负能量 -k² 对应的弱特征函数。 -/
def IsNegativeEigenfunction (W : ℝ → ℝ) (k : ℝ) (u : H1) : Prop :=
  0 < k ∧ ∀ v : H1, schrodingerForm W v u = -(k ^ 2 : ℝ) * l2Pairing v u

def IsOrthonormalFamily {N : ℕ} (u : Fin N → H1) : Prop :=
  ∀ i j, l2Pairing (u i) (u j) = if i = j then 1 else 0

/-- 在 ℝ≥0∞ 中对大小不受限制的有限族取上确界，从而计入整个和。 -/
def negativeMoment (γ : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (u : Fin N → H1) (k : Fin N → ℝ)
    (_ : IsOrthonormalFamily u) (_ : ∀ i, IsNegativeEigenfunction W (k i) (u i)),
      ∑ i, (ENNReal.ofReal (k i)) ^ (2 * γ)

/-- 至多保留一个负特征值所得的矩。 -/
def oneStateMoment (γ : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (u : H1) (k : ℝ) (_ : l2Pairing u u = 1)
    (_ : IsNegativeEigenfunction W k u), (ENNReal.ofReal k) ^ (2 * γ)

def Admissible (γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ᵐ x : ℝ, 0 ≤ W x) ∧ MemLp W (ENNReal.ofReal (γ + 1 / 2)) volume

def potentialMass (γ : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, (ENNReal.ofReal (W x)) ^ (γ + 1 / 2)

def semiclassicalConstant (γ : ℝ) : ℝ :=
  Real.Gamma (γ + 1) / (2 * Real.sqrt Real.pi * Real.Gamma (γ + 3 / 2))

def sharpConstant (γ : ℝ) : ℝ :=
  2 * ((γ - 1 / 2) / (γ + 1 / 2)) ^ (γ - 1 / 2) * semiclassicalConstant γ

def optimalConstant (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : ℝ → ℝ) (_ : Admissible γ W) (_ : 0 < potentialMass γ W),
    negativeMoment γ W / potentialMass γ W

def oneStateConstant (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : ℝ → ℝ) (_ : Admissible γ W) (_ : 0 < potentialMass γ W),
    oneStateMoment γ W / potentialMass γ W

def equalityPotential (γ : ℝ) (x : ℝ) : ℝ :=
  let r := (γ - 1 / 2)⁻¹
  (r + 1) * (Real.cosh (r * x))⁻¹ ^ 2

/-- 完整的谱界、最优常数以及在显式给出的势函数处取等号的结论。 -/
def MainClaim : Prop :=
  ∀ γ : ℝ, 1 / 2 < γ → γ < 3 / 2 →
    (∀ W : ℝ → ℝ, Admissible γ W →
      negativeMoment γ W ≤ ENNReal.ofReal (sharpConstant γ) * potentialMass γ W) ∧
    optimalConstant γ = ENNReal.ofReal (sharpConstant γ) ∧
    oneStateConstant γ = ENNReal.ofReal (sharpConstant γ) ∧
    Admissible γ (equalityPotential γ) ∧
    0 < potentialMass γ (equalityPotential γ) ∧
    negativeMoment γ (equalityPotential γ) =
      ENNReal.ofReal (sharpConstant γ) * potentialMass γ (equalityPotential γ)

/-- 完整的最优 Lieb–Thirring 界、两个最优常数以及在显式给出的势函数处
成立的等式。这里不作有限谱截断。 -/
theorem sharp_lieb_thirring : MainClaim := by
  sorry

end SharpLiebThirring
end

end OAI

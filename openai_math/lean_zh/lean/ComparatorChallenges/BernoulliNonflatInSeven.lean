import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Bernoulli
open scoped _root_.Bernoulli

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- 支集紧含于给定开集的光滑实值测试函数。 -/
def Test {d : ℕ} (D : Set (Space d)) (φ : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- 分布意义下的梯度，沿每个常向量方向作检验。 -/
def WeakGradient {d : ℕ} (D : Set (Space d))
    (u : Space d → ℝ) (G : Space d → Space d) : Prop :=
  ∀ φ, Test D φ → ∀ h : Space d,
    (∫ x in D, u x * (fderiv ℝ φ x) h) =
      -(∫ x in D, inner ℝ (G x) h * φ x)

/-- H¹(D) 中的函数及其弱梯度。 -/
def H1 {d : ℕ} (D : Set (Space d))
    (u : Space d → ℝ) (G : Space d → Space d) : Prop :=
  MemLp u 2 (volume.restrict D) ∧
  MemLp G 2 (volume.restrict D) ∧ WeakGradient D u G

/-- H¹₀(D) 是紧支集 C∞ 函数在 H¹ 中的闭包。
两个 L² 误差均趋于零。这并不要求比较函数本身光滑。 -/
def H10 {d : ℕ} (D : Set (Space d))
    (u : Space d → ℝ) (G : Space d → Space d) : Prop :=
  H1 D u G ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : Space d → ℝ,
    Test D φ ∧
    eLpNorm (fun x => u x - φ x) 2 (volume.restrict D) < ENNReal.ofReal ε ∧
    eLpNorm (fun x => G x - gradient φ x) 2 (volume.restrict D) < ENNReal.ofReal ε

/-- 开集上逐球定义的 H¹_loc 条件（各球的闭包均为 D 内的紧集）。 -/
def H1Loc {d : ℕ} (D : Set (Space d))
    (u : Space d → ℝ) (G : Space d → Space d) : Prop :=
  ∀ c : Space d, ∀ r : ℝ, 0 < r → Metric.closedBall c r ⊆ D →
    H1 (Metric.ball c r) u G

/-- 体积项系数为一的完整 Bernoulli 能量，并非仅取 Dirichlet 能量。 -/
def energy {d : ℕ} (D : Set (Space d))
    (u : Space d → ℝ) (G : Space d → Space d) : ℝ :=
  ∫ x in D, ‖G x‖ ^ 2 + if 0 < u x then (1 : ℝ) else 0

/-- 在每个球上作完整的局部比较。比较函数及其梯度可取球上的任意
Sobolev 代表元，并要求比较函数与原函数之差的迹为零。 -/
def LocalMinimizer {d : ℕ} (D : Set (Space d)) (u : Space d → ℝ) : Prop :=
  IsOpen D ∧ ∃ G : Space d → Space d,
    H1Loc D u G ∧ (∀ᵐ x ∂volume.restrict D, 0 ≤ u x) ∧
    ∀ c : Space d, ∀ r : ℝ, 0 < r → Metric.closedBall c r ⊆ D →
      ∀ (v : Space d → ℝ) (V : Space d → Space d),
        H1 (Metric.ball c r) v V →
        (∀ᵐ x ∂volume.restrict (Metric.ball c r), 0 ≤ v x) →
        H10 (Metric.ball c r) (fun x => v x - u x) (fun x => V x - G x) →
        energy (Metric.ball c r) u G ≤ energy (Metric.ball c r) v V

/-- 非负的全局极小化函数，对所有球心和所有正半径均作比较。 -/
def GlobalMinimizer {d : ℕ} (u : Space d → ℝ) : Prop :=
  LocalMinimizer Set.univ u

def OneHomogeneous {d : ℕ} (u : Space d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume, u (r • x) = r * u x

def Nonzero {d : ℕ} (u : Space d → ℝ) : Prop :=
  ¬ (u =ᵐ[volume] fun _ => 0)

/-- 平坦性指 H¹ 代表元几乎处处相等。 -/
def Flat {d : ℕ} (u : Space d → ℝ) : Prop :=
  ∃ e : Space d, ‖e‖ = 1 ∧ ∀ᵐ x ∂volume, u x = max (inner ℝ x e) 0

theorem nonflat_in_seven : ∃ u : Space 7 → ℝ,
    GlobalMinimizer u ∧ Nonzero u ∧ OneHomogeneous u ∧ ¬ Flat u := by
  sorry

end Bernoulli

end

end OAI

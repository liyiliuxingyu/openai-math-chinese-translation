import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- R^n 上的光滑正定协变度量张量。 -/
structure SmoothMetric (n : ℕ) where
  coeff : Space n → Mat n
  smooth : ∀ i j, ContDiff ℝ ∞ (fun x => coeff x i j)
  positive : ∀ x, (coeff x).PosDef

/-- 坐标方向导数。 -/
def coordDeriv {n : ℕ} (i : Fin n) (f : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- 单一全局笛卡尔坐标图中的 Levi-Civita 联络。 -/
def christoffel {n : ℕ} (g : SmoothMetric n) (x : Space n)
    (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g.coeff x)⁻¹ k l *
    (coordDeriv i (fun y => g.coeff y j l) x +
     coordDeriv j (fun y => g.coeff y i l) x -
     coordDeriv l (fun y => g.coeff y i j) x)

/-- Ricci 张量，采用标准圆球面具有正 Ricci 曲率的约定。 -/
def ricci {n : ℕ} (g : SmoothMetric n) (x : Space n) (i j : Fin n) : ℝ :=
  (∑ k, (coordDeriv k (fun y => christoffel g y k i j) x -
    coordDeriv j (fun y => christoffel g y k i k) x)) +
  ∑ k, ∑ l, (christoffel g x k i j * christoffel g x l k l -
    christoffel g x l i k * christoffel g x k j l)

def RicciNonnegative {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∀ (x v : Space n), 0 ≤ ∑ i, ∑ j, ricci g x i j * v i * v j

/-- 协变 Hessian 的迹，即 Laplace-Beltrami 算子。 -/
def laplaceBeltrami {n : ℕ} (g : SmoothMetric n) (u : Space n → ℝ)
    (x : Space n) : ℝ :=
  ∑ i, ∑ j, (g.coeff x)⁻¹ i j *
    (coordDeriv i (coordDeriv j u) x - ∑ k, christoffel g x k i j * coordDeriv k u x)

/-- 定义在单位参数区间上的路径的黎曼长度。 -/
def pathLength {n : ℕ} (g : SmoothMetric n) (γ : ℝ → Space n) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt
    (∑ i, ∑ j, g.coeff (γ t) i j * deriv γ t i * deriv γ t j)

/-- 所有光滑路径长度的下确界，即内蕴黎曼距离。 -/
def distance {n : ℕ} (g : SmoothMetric n) (x y : Space n) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → Space n,
    ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = pathLength g γ}

/-- 内蕴距离下的序列完备性，不采用背景距离。 -/
def Complete {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∀ z : ℕ → Space n,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, distance g (z p) (z q) < ε) →
    ∃ x : Space n, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, distance g (z p) x < ε

def EuclideanNearOrigin {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : Space n, (∑ i, x i ^ 2) < ε ^ 2 → g.coeff x = 1

/-- 内蕴开球的黎曼测度，允许取无穷大。 -/
def ballVolume {n : ℕ} (g : SmoothMetric n) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x : Space n | distance g 0 x < R},
    ENNReal.ofReal (Real.sqrt (g.coeff x).det) ∂volume

/-- 通常的欧氏单位球在笛卡尔坐标下的 Lebesgue 体积。 -/
def omega (n : ℕ) : ℝ≥0∞ :=
  volume {x : Space n | (∑ i, x i ^ 2) < 1}

/-- 体积比的极限有限、为正且严格小于一。 -/
def PositiveSubunitAVR {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    Tendsto (fun R : ℝ => ballVolume g R / (omega n * ENNReal.ofReal (R ^ n)))
      atTop (𝓝 (ENNReal.ofReal a))

/-- 属于实际的空间 H_k，要求在每一点都满足给定的界。 -/
def HarmonicGrowth {n : ℕ} (g : SmoothMetric n) (k : ℕ) (u : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ (∀ x, laplaceBeltrami g u x = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + distance g 0 x) ^ k


def euclideanDimension (n k : ℕ) : ℕ :=
  (n + k - 1).choose k + (n + k - 2).choose (k - 1)

/-- 原稿中无附加条件的主要存在性断言。 -/
def MainClaim : Prop :=
  ∃ (n k : ℕ) (g : SmoothMetric n), Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧
    Complete g ∧ RicciNonnegative g ∧ EuclideanNearOrigin g ∧ PositiveSubunitAVR g ∧
    ∃ u : Fin (euclideanDimension n k + 1) → (Space n → ℝ),
      LinearIndependent ℝ u ∧ ∀ i, HarmonicGrowth g k (u i)

theorem main : MainClaim := by sorry

end HarmonicCounterexample

end

end OAI

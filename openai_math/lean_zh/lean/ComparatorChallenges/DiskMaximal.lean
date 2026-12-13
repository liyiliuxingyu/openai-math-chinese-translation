import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

open MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

noncomputable section
namespace CenteredDiskEndpoint

/-- 欧氏平面，此处不采用赋予最大值范数的乘积空间。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 对函数绝对值作圆盘平均，保留可能出现的无穷值。 -/
def absoluteDiskAverage (f : Plane → ℝ) (x : Plane) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ y in Metric.ball x r, ENNReal.ofReal |f y|) /
    ENNReal.ofReal (Real.pi * r ^ 2)

/-- 真正的中心圆盘极大函数，半径遍取所有正实数。 -/
def maximal (f : Plane → ℝ) (x : Plane) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), absoluteDiskAverage f x r

/-- 实值代表元。端点结论还断言 `maximal f` 几乎处处有限。 -/
def maximalReal (f : Plane → ℝ) (x : Plane) : ℝ := (maximal f x).toReal

/-- 光滑检验函数对第 i 个坐标的偏导数。 -/
def testPartial (φ : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- 用向量值函数表示的一阶分布导数。 -/
def HasWeakGradient (f : Plane → ℝ) (g : Plane → Plane) : Prop :=
  ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ i : Fin 2, (∫ x, f x * testPartial φ i x) = -∫ x, g x i * φ x

/-- 局部 W^(1,1) 空间，采用相同的分布梯度约定表述。 -/
def InW11Loc (f : Plane → ℝ) : Prop :=
  LocallyIntegrable f ∧
    ∃ g : Plane → Plane, LocallyIntegrable g ∧ HasWeakGradient f g

/-- 以欧氏范数度量梯度时的 L1 范数。 -/
def gradientNorm (g : Plane → Plane) : ℝ := ∫ x, ‖g x‖

/-- 精确的端点结论，包括转为实值代表元之前的有限性。
对输入函数的梯度作全称量化，使范数界不依赖于
弱导数代表元的选取。 -/
def EndpointStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Plane → ℝ) (g : Plane → Plane),
      Integrable f → Integrable g → HasWeakGradient f g →
      (∀ᵐ x, maximal f x ≠ ⊤) ∧
      LocallyIntegrable (maximalReal f) ∧
      InW11Loc (maximalReal f) ∧
      ∃ G : Plane → Plane, Integrable G ∧
        HasWeakGradient (maximalReal f) G ∧ gradientNorm G ≤ C * gradientNorm g

theorem main_endpoint : EndpointStatement := by
  sorry

end CenteredDiskEndpoint

end

end OAI

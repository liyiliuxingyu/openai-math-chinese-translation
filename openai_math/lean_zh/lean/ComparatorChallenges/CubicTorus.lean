import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubicTorus

abbrev Cover := EuclideanSpace ℝ (Fin 3)
abbrev Torus := PiLp 2 (fun _ : Fin 3 => AddCircle (1 : ℝ))

/-- 正交归一坐标下的商映射 R³ → R³/Z³。 -/
def quotientMap (x : Cover) : Torus :=
  WithLp.toLp 2 (fun i => (x i : AddCircle (1 : ℝ)))

/-- 一个体积为一的基本域。其边界不影响积分。 -/
def fundamentalCube : Set Cover := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- 单位平坦环面的黎曼体积测度。 -/
def torusVolume : Measure Torus :=
  Measure.map quotientMap (volume.restrict fundamentalCube)

/-- 欧氏覆叠空间中的整数格向量。 -/
def latticeVector (n : Fin 3 → ℤ) : Cover := WithLp.toLp 2 (fun i => (n i : ℝ))

/-- 平坦环面上各点处长度均至多为一的光滑向量场，
表示为欧氏覆叠空间上的 Z³ 周期向量场。显式指定 ℕ∞ 类型的指标表示
C^∞ 光滑性。在这一版 Mathlib 中，WithTop ℕ∞ 的顶元表示解析性。 -/
def AdmissibleField (F : Cover → Cover) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧
  (∀ (n : Fin 3 → ℤ) (x : Cover), F (x + latticeVector n) = F x) ∧
  ∀ x, ‖F x‖ ≤ 1

/-- 正交归一坐标标架下的欧氏散度。 -/
def divergence (F : Cover → Cover) (x : Cover) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ F x (EuclideanSpace.single i 1)) i

/-- De Giorgi 周长，允许取无穷大，对 E 不加正则性假设。 -/
def perimeter (E : Set Torus) : ℝ≥0∞ :=
  ⨆ (F : Cover → Cover) (_ : AdmissibleField F),
    ENNReal.ofReal (∫ x in fundamentalCube ∩ quotientMap ⁻¹' E, divergence F x)

/-- 有限周长的可测区域，包括在零测集上作出的各种修改。 -/
def FinitePerimeter (E : Set Torus) : Prop :=
  NullMeasurableSet E torusVolume ∧ perimeter E < ⊤

/-- 在指定体积约束下使周长达到全局最小值的区域。 -/
def IsMinimizerAt (V : ℝ) (E : Set Torus) : Prop :=
  FinitePerimeter E ∧ torusVolume E = ENNReal.ofReal V ∧
  ∀ F : Set Torus, FinitePerimeter F → torusVolume F = ENNReal.ofReal V →
    perimeter E ≤ perimeter F

/-- 单位环面的候选等周剖面函数。 -/
def candidateProfile (V : ℝ) : ℝ :=
  let v := min V (1 - V)
  min ((36 * Real.pi) ^ (1 / 3 : ℝ) * v ^ (2 / 3 : ℝ))
    (min (2 * Real.sqrt (Real.pi * v)) 2)

/-- 以原点为中心的标准球。在所列分支上，其半径小于 1/2。 -/
def canonicalBall (V : ℝ) : Set Torus :=
  Metric.ball 0 ((3 * V / (4 * Real.pi)) ^ (1 / 3 : ℝ))

/-- 围绕第 0 个坐标方向上最短闭测地线的标准管状区域。 -/
def canonicalTube (V : ℝ) : Set Torus :=
  {x | ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 < (Real.sqrt (V / Real.pi)) ^ 2}

/-- 两个平行坐标环面之间宽度为 V 的标准板状区域。 -/
def canonicalSlab (V : ℝ) : Set Torus := {x | ‖x 0‖ < V / 2}

/-- 两区域经环境平坦空间的等距变换后，至多相差一个零测集。 -/
def CongruentAE (E F : Set Torus) : Prop :=
  ∃ φ : Torus ≃ᵢ Torus, E =ᵐ[torusVolume] (φ '' F)

/-- 精确取各相的闭区间，因此相邻类型并列取最优值时，两种类型均包括在内。 -/
def SmallStandardRegion (V : ℝ) (E : Set Torus) : Prop :=
  (V ≤ 4 * Real.pi / 81 ∧ CongruentAE E (canonicalBall V)) ∨
  (4 * Real.pi / 81 ≤ V ∧ V ≤ 1 / Real.pi ∧ CongruentAE E (canonicalTube V)) ∨
  (1 / Real.pi ≤ V ∧ CongruentAE E (canonicalSlab V))

/-- 各体积的内部取值下的等号成立情形，包括取补集所得的情形。 -/
def StandardRegionAt (V : ℝ) (E : Set Torus) : Prop :=
  if V ≤ 1 / 2 then SmallStandardRegion V E
  else SmallStandardRegion (1 - V) Eᶜ

/-- 对体积的内部取值，最小值的达到、最优等周剖面函数及全部等号成立情形。 -/
theorem unit_cubic_isoperimetric (V : ℝ) (hV : V ∈ Ioo 0 1) :
    (∃ E : Set Torus, IsMinimizerAt V E) ∧
    (∀ E : Set Torus, IsMinimizerAt V E →
      perimeter E = ENNReal.ofReal (candidateProfile V)) ∧
    (∀ E : Set Torus, IsMinimizerAt V E ↔ StandardRegionAt V E) := by
  sorry

end CubicTorus
end

end OAI

module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

@[expose] public noncomputable section

open scoped Manifold Topology ContDiff
open MeasureTheory

namespace OAI.Yamabe

abbrev Coord4 := EuclideanSpace ℝ (Fin 4)

abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)

/-- 判定光滑结构是否为非标准结构时不考虑定向。同胚还蕴含紧性、
Hausdorff 分离性和第二可数性。 -/
def ExoticFourSphere (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X] : Prop :=
  IsManifold (𝓡 4) ∞ X ∧ Nonempty (X ≃ₜ Sphere4) ∧ ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)

section

variable (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X]
  [IsManifold (𝓡 4) ∞ X]

/-- Mathlib 中四维流形上的光滑 Riemann 度量。 -/
abbrev SmoothMetric :=
  Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ Coord4 (TangentSpace (𝓡 4) (M := X))

variable {X}

namespace SmoothMetric

/-- 标准坐标向量。 -/
def e (i : Fin 4) : Coord4 := EuclideanSpace.single i 1

/-- 四行四列的实矩阵。 -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- 坐标图中的度量分量。在该坐标图的像中的点 `y` 处求值。 -/
def coeff (g : SmoothMetric X) (x : X) (y : Coord4) : Mat :=
  let ψ := (chartAt Coord4 x).symm
  let dψ := mfderiv (𝓡 4) (𝓡 4) ψ y
  Matrix.of fun i j ↦ g.inner (ψ y) (dψ (e i)) (dψ (e j))

/-- 坐标导数 ∂ᵢ f。 -/
def partialCoord (i : Fin 4) (f : Coord4 → ℝ) (y : Coord4) : ℝ :=
  fderiv ℝ f y (e i)

/-- 系数为 h 的度量的 Christoffel 符号 Γᵏᵢⱼ。 -/
def christoffel (h : Coord4 → Mat) (k i j : Fin 4) (y : Coord4) : ℝ :=
  ∑ l, (h y)⁻¹ k l *
    (partialCoord i (fun z ↦ h z l j) y +
     partialCoord j (fun z ↦ h z i l) y -
     partialCoord l (fun z ↦ h z i j) y) / 2

/-- Ricci 张量分量 trace(w ↦ R(w, ∂ᵢ)∂ⱼ) 的坐标表达式。 -/
def ricci (h : Coord4 → Mat) (i j : Fin 4) (y : Coord4) : ℝ :=
  let Γ := christoffel h
  ∑ k, (partialCoord k (Γ k i j) y - partialCoord i (Γ k k j) y +
         ∑ l, (Γ k k l y * Γ l i j y - Γ k i l y * Γ l k j y))

/-- 标量曲率（约定标准圆球面的标量曲率为正）。 -/
def scalarCurvature (g : SmoothMetric X) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let h := g.coeff x
  ∑ i, ∑ j, (h y)⁻¹ i j * ricci h i j y

/-- |du|². -/
def gradSq (g : SmoothMetric X) (u : X → ℝ) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let f := u ∘ (chartAt Coord4 x).symm
  ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * partialCoord i f y * partialCoord j f y

variable [MeasurableSpace X]

/-- 若一个测度在每个坐标图中的坐标表达式均为 sqrt(det g) 乘以 Lebesgue 测度，
则称之为体积测度。 -/
def IsVolume (g : SmoothMetric X) (μ : Measure X) : Prop :=
  ∀ (x : X) (s : Set Coord4), MeasurableSet s → s ⊆ (chartAt Coord4 x).target →
    μ ((chartAt Coord4 x).symm '' s) =
      ∫⁻ y in s, ENNReal.ofReal (Real.sqrt (g.coeff x y).det)

/-- 体积测度（在它存在且唯一时）。 -/
def vol (g : SmoothMetric X) : Measure X :=
  Classical.epsilon g.IsVolume

/-- ‖R⁻‖₂. -/
def negNorm (g : SmoothMetric X) : ℝ :=
  Real.sqrt (∫ x, (max (-g.scalarCurvature x) 0) ^ 2 ∂g.vol)

/-- 四维 Yamabe 商，在光滑正函数 u 上求值。 -/
def yamabeQuotient (g : SmoothMetric X) (u : X → ℝ) : ℝ :=
  (∫ x, 6 * g.gradSq u x + g.scalarCurvature x * (u x) ^ 2 ∂g.vol) /
    Real.sqrt (∫ x, (u x) ^ 4 ∂g.vol)

/-- Yamabe 商在所有光滑正函数上的下确界。 -/
def yamabeConstant (g : SmoothMetric X) : EReal :=
  ⨅ (u : X → ℝ) (_ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (_ : ∀ x, 0 < u x), (g.yamabeQuotient u : EReal)

end SmoothMetric

variable (X) [MeasurableSpace X]

/-- 所有光滑度量的 Yamabe 常数的上确界。 -/
def yamabeInvariant : EReal :=
  ⨆ g : SmoothMetric X, g.yamabeConstant

/-- 曲率和 Yamabe 不变量的一致界，以及体积测度的唯一性。 -/
def YamabeBounds (c : ℝ) : Prop :=
  (∀ g : SmoothMetric X, (∃! μ, g.IsVolume μ) ∧ c ≤ g.negNorm) ∧
    ((-8 * Real.sqrt 2 * Real.pi : ℝ) : EReal) ≤ yamabeInvariant X ∧
    yamabeInvariant X ≤ ((-c : ℝ) : EReal)

end

/-- 存在无穷多个两两不微分同胚、具有非标准光滑结构的四维球面，以及一个共同常数
`c > 0`，使每个球面上的每个光滑度量都满足 `‖R⁻‖₂ ≥ c`，
且每个球面的 Yamabe 不变量均属于区间 `[-8√2π, -c]`。 -/
theorem family :
  ∃ c : ℝ, 0 < c ∧
  ∃ (X : ℕ → Type)
    (_ : ∀ i, TopologicalSpace (X i))
    (_ : ∀ i, ChartedSpace Coord4 (X i))
    (_ : ∀ i, IsManifold (𝓡 4) ∞ (X i))
    (_ : ∀ i, MeasurableSpace (X i))
    (_ : ∀ i, BorelSpace (X i)),
    (∀ i, ExoticFourSphere (X i) ∧ YamabeBounds (X i) c) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₘ⟮𝓡 4, 𝓡 4⟯ X j) := by
  sorry

end OAI.Yamabe

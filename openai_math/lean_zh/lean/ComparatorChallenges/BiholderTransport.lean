import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

open Set MeasureTheory Manifold Bundle
open scoped ContDiff Manifold ENNReal NNReal Topology

namespace WeakMTWTransport

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section MetricDefinitions

variable {M : Type*} [MetricSpace M]

/-- 代价为距离平方的一半。 -/
def cost (x y : M) : ℝ := dist x y ^ 2 / 2

/-- 将 Hausdorff 测度归一化为欧氏体积。 -/
def euclideanVolumeFactor (n : ℕ) : ℝ≥0∞ :=
  volume (Metric.ball (0 : Model n) 1) /
    (Measure.hausdorffMeasure (n : ℝ) : Measure (Model n))
      (Metric.ball (0 : Model n) 1)

variable [MeasurableSpace M]

/-- 经过归一化、在欧氏空间中与 Lebesgue 测度一致的 Riemann 体积。 -/
def metricVolume [BorelSpace M] (n : ℕ) : Measure M :=
  euclideanVolumeFactor n • Measure.hausdorffMeasure (n : ℝ)

/-- 介于给定上下界之间的几乎处处可测的概率密度。 -/
def AdmissibleDensity (vol : Measure M) (lam cap : ℝ) (rho : M → ℝ) : Prop :=
  AEMeasurable rho vol ∧ Integrable rho vol ∧
  (∫ x, rho x ∂vol) = 1 ∧ (∀ᵐ x ∂vol, lam ≤ rho x ∧ rho x ≤ cap)

/-- 将测度乘以密度，忽略零测集上例外的负值。 -/
def densityMeasure (vol : Measure M) (rho : M → ℝ) : Measure M :=
  vol.withDensity (fun x => ENNReal.ofReal (rho x))

/-- Monge 极小化问题的最优性。 -/
def IsOptimalMap (vol : Measure M) (rho0 rho1 : M → ℝ) (T : M → M) : Prop :=
  Measurable T ∧ Measure.map T (densityMeasure vol rho0) = densityMeasure vol rho1 ∧
  ∀ S : M → M, Measurable S →
    Measure.map S (densityMeasure vol rho0) = densityMeasure vol rho1 →
    (∫ x, cost x (T x) * rho0 x ∂vol) ≤
      (∫ x, cost x (S x) * rho0 x ∂vol)

/-- 两个全局估计的指数和常数分别完全相同。 -/
def BiHolderEstimate (alpha C : ℝ) (T : M ≃ₜ M) : Prop :=
  (∀ x x', dist (T x) (T x') ≤ C * (dist x x') ^ alpha) ∧
  (∀ y y', dist (T.symm y) (T.symm y') ≤ C * (dist y y') ^ alpha)

end MetricDefinitions

section RiemannianDefinitions

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℝ, Model n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]

/-- 给定初始切向量、以仿射参数表示的完备测地线。
用局部的度量极小性内蕴地定义 Riemann 测地线。 -/
def IsGeodesicWithInitialData (x : M) (v : TangentSpace 𝓘(ℝ, Model n) x)
    (gamma : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞ gamma ∧
  (⟨gamma 0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) gamma 0 (1 : ℝ)⟩ :
    TangentBundle 𝓘(ℝ, Model n) M) = ⟨x, v⟩ ∧
  ∀ t : ℝ, ∃ eps : ℝ, 0 < eps ∧
    ∀ s u : ℝ, |s - t| < eps → |u - t| < eps →
      dist (gamma s) (gamma u) = |s - u| * ‖v‖

/-- 在时刻一对由初始数据确定的测地线求值。 -/
def riemannianExp (x : M) (v : TangentSpace 𝓘(ℝ, Model n) x) : M := by
  classical
  exact if h : ∃ gamma, IsGeodesicWithInitialData x v gamma then (Classical.choose h) 1 else x

/-- 用可延长且延长后仍最短的向量定义的开单射域。 -/
def injectivityDomain (x : M) : Set (TangentSpace 𝓘(ℝ, Model n) x) :=
  {p | ∃ a : ℝ, 1 < a ∧ dist x (riemannianExp x (a • p)) = a * ‖p‖}

/-- 带因子 -3/2 的 Ma–Trudinger–Wang 四阶导数。 -/
def mtw (x : M) (p xi eta : TangentSpace 𝓘(ℝ, Model n) x) : ℝ :=
  -(3 / 2 : ℝ) *
    iteratedDeriv 2 (fun s : ℝ =>
      iteratedDeriv 2 (fun t : ℝ =>
        cost (riemannianExp x (t • xi)) (riemannianExp x (p + s • eta))) 0) 0

/-- 弱 MTW 条件仅对内点速度及彼此正交的测试向量提出。 -/
def WeakMTW : Prop :=
  ∀ (x : M) (p : TangentSpace 𝓘(ℝ, Model n) x), p ∈ injectivityDomain x →
    ∀ xi eta : TangentSpace 𝓘(ℝ, Model n) x,
      inner ℝ xi eta = 0 → 0 ≤ mtw x p xi eta

end RiemannianDefinitions

/-- 在满足弱 MTW 条件的紧连通光滑 Riemann 流形上，
对介于固定上下界之间的所有密度，最优输运映射一致双 Hölder 连续。 -/
theorem uniform_biHolder_transport
    {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
      (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Model n) M]
    [MeasurableSpace M] [BorelSpace M]
    (hmtw : WeakMTW (n := n) (M := M))
    (lam cap : ℝ) (hlam : 0 < lam) (hcap : lam ≤ cap)
    (hclass : ∃ rho : M → ℝ, AdmissibleDensity (metricVolume n) lam cap rho) :
    ∃ alpha C : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ C ∧
      ∀ rho0 rho1 : M → ℝ,
        AdmissibleDensity (metricVolume n) lam cap rho0 →
        AdmissibleDensity (metricVolume n) lam cap rho1 →
        ∃ T : M ≃ₜ M,
          IsOptimalMap (metricVolume n) rho0 rho1 T ∧
          (∀ S : M → M, IsOptimalMap (metricVolume n) rho0 rho1 S →
            S =ᵐ[densityMeasure (metricVolume n) rho0] T) ∧
          BiHolderEstimate alpha C T := by
  sorry

end WeakMTWTransport

end

end OAI

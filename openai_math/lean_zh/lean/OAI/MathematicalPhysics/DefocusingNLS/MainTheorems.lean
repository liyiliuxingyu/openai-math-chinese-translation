import OAI.MathematicalPhysics.DefocusingNLS.Certificates.RectangleRouche
import OAI.MathematicalPhysics.DefocusingNLS.Nonlinear.GaussianCounterexample
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! # 散焦 Schrödinger 方程的稳定爆破

定理 1.1 和推论 1.2 出自 OpenAI 的论文 *环面上超临界散焦 Schrödinger 方程的
稳定自相似爆破*（2026 年九月）。
-/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup IsClassicalDefocusingFlow
  maximalSobolevInteractionDomain

/-- 定理 1.1 表明，对于任意大的某些奇数次幂，十二维环面上存在一个非空开族，
其中的经典解均在有限时间内发生自相似爆破。 -/
theorem stable_blowup (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧ ∀ f ∈ U,
        IsClassicalDefocusingFlow k (by linarith) ((p - 1) / 2) f ∧
        HasFiniteTimeSelfSimilarBlowup k (by linarith) ((p - 1) / 2)
          (1 / ((p : ℝ) - 1)) f :=
  stable_blowup_conditional rectangle_rouche p₀

/-- 推论 1.2 表明，对每个容许的高斯傅里叶衰减指数，
同一个爆破解开族都有正的高斯概率。 -/
theorem gaussian_blowup (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧
      (∀ f ∈ U, IsClassicalDefocusingFlow k (by linarith) ((p - 1) / 2) f ∧
        HasFiniteTimeSelfSimilarBlowup k (by linarith) ((p - 1) / 2)
          (1 / ((p : ℝ) - 1)) f) ∧
      ∀ α : ℝ, (k : ℝ) + 6 < α →
        (∀ᵐ g ∂fourierGaussianLaw, Memℓp (weightedGaussianCoefficient k α g) 2) ∧
        (∀ᵐ g ∂fourierGaussianLaw, ∀ n,
          sobolevFourierCoefficient k (weightedGaussianVector k α g) n =
            (1 + ‖n‖ ^ 2) ^ (-α / 2) • g n) ∧
        0 < weightedGaussianLaw k α U :=
  gaussian_blowup_conditional rectangle_rouche p₀

/-- 特别地，高斯初值所对应的解并非几乎必然可全局延拓。 -/
theorem gaussian_not_almost_sure_global (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∀ α : ℝ, (k : ℝ) + 6 < α →
        ¬ ∀ᵐ f ∂weightedGaussianLaw k α,
          maximalSobolevInteractionDomain k (by linarith) ((p - 1) / 2) f = univ :=
  gaussian_not_almost_sure_global_conditional rectangle_rouche p₀

end DefocusingNLS

end OAI

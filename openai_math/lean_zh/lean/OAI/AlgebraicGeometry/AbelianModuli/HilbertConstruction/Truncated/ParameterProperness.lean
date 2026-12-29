import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ProperProducts
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated.GradedParameters
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 参数概形的固有性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated.ParameterProperness

noncomputable section

/-! 所构造的有限商参数概形和乘法参数概形在基底上都是固有的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable (σ : Type v) [Finite σ] (B : ℕ) (r : ℕ → ℕ) (S : Scheme.{max u v})

instance truncatedQuotientParameters_proper :
    IsProper (QuotientParameters.truncatedQuotientParameters.{u, v} σ B r S).hom := by
  apply HilbertConstruction.Finite.ProperProducts.overFinProduct_proper
  intro d
  exact Grassmann.ParameterScheme.grassmannParameterScheme_proper S

instance truncatedGradedParameters_proper :
    IsProper (GradedParameters.truncatedGradedParameters.{u, v} σ B r S).hom := by
  rw [← (GradedParameters.truncatedGradedInclusion σ B r S).w]
  infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated.ParameterProperness

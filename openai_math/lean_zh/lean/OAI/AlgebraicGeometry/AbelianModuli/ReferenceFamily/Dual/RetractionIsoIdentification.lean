import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Pullback.RetractionIso
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Normalized.SmoothAffineDualProduct
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 回缩同构的识别 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.RetractionIsoIdentification

noncomputable section

/-! 原来的对偶数纤维比较同构就是基概形之间的
实际回缩所对应的典范比较同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

theorem dualProductSpecialFiberIso_eq_retraction (k : Type) [CommRing k] :
    Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso k = Pullback.RetractionIso.pullbackRetractionIso
      (Smooth.AffineDualProduct.dualBaseProjection k) (Smooth.AffineDualProduct.dualBaseReduction k) (Normalized.SmoothAffineDualProduct.dualBaseReduction_projection k) := by
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.RetractionIsoIdentification

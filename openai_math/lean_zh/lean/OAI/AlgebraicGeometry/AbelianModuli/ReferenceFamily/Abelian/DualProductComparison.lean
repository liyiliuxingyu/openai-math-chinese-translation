import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.NormalizedDual.ProductGroupIso
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.FamilyTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.RepresentingIsoPoints
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.BaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 对偶数情形的乘积比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Abelian.DualProductComparison

noncomputable section

/-! 实际阿贝尔乘积的可表 Picard 对偶具有到
特殊纤维的常值对偶的典范保基点比较映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

variable {g : ℕ} (A : HilbertConstruction.Abelian.Schemes.AbelianScheme g (Spec (.of (DualNumber ℂ))))
    (D : HilbertConstruction.Dual.Data.DualAbelianData A)
    (e : A.scheme ≅ ((A.pullback (Smooth.AffineDualProduct.dualBaseReduction ℂ)).pullback (Smooth.AffineDualProduct.dualBaseProjection ℂ)).scheme)
    [IsMonHom e.hom]

def abelianDualProductComparison :
    D.abelian.scheme ≅ ((D.abelian.pullback (Smooth.AffineDualProduct.dualBaseReduction ℂ)).pullback (Smooth.AffineDualProduct.dualBaseProjection ℂ)).scheme :=
  (D.familyTransport e).uniqueUnderlyingIso
    ((D.pullback (Smooth.AffineDualProduct.dualBaseReduction ℂ)).pullback (Smooth.AffineDualProduct.dualBaseProjection ℂ))

theorem abelianDualProductComparison_pointed :
    η[D.abelian.scheme] ≫ (abelianDualProductComparison A D e).hom =
      η[((D.abelian.pullback (Smooth.AffineDualProduct.dualBaseReduction ℂ)).pullback (Smooth.AffineDualProduct.dualBaseProjection ℂ)).scheme] :=
  (D.familyTransport e).uniqueUnderlyingIso_preserves_unit
    ((D.pullback (Smooth.AffineDualProduct.dualBaseReduction ℂ)).pullback (Smooth.AffineDualProduct.dualBaseProjection ℂ))

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Abelian.DualProductComparison

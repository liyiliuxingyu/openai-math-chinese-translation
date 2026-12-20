import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FixedDimension.GroupPointData
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.GroupUniversalFamilyRecovery
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 泛群的恢复 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Fixed.GroupUniversalRecovery

noncomputable section

/-! 整体 Hilbert 群参数概形的一个点可恢复泛族的原生拉回
及其群概形结构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (S : Scheme.{u}) [IsNoetherian S] (n : ℕ) (P : Polynomial ℚ) (g : ℕ) (Pm Pi : Polynomial ℚ)
variable {T : Over S} (y : T ⟶ FixedDimension.GroupGlobalParameter.fixedDimensionHilbertGroupParameter S n P g Pm Pi)

def fixedDimensionHilbertGroupPointRelativeMap :
    Over.mk ((FixedDimension.GroupPointData.fixedDimensionHilbertGroupPointEquiv S n P g Pm Pi T y).1.left) ⟶
      FixedDimension.GroupParameters.fixedDimensionHilbertGroupRelativeParameter S n P g Pm Pi :=
  (CompositeParameterPoints.compositeParameterPointEquiv (FixedDimension.Parameters.fixedDimensionHilbertParameter S n P g)
    (FixedDimension.GroupParameters.fixedDimensionHilbertGroupRelativeParameter S n P g Pm Pi) T y).2

def fixedDimensionHilbertGroupPointFamilyIso :
    (Over.pullback y.left).obj (FixedDimension.GroupParameters.fixedDimensionHilbertGroupUniversalFamily S n P g Pm Pi) ≅
      (FixedDimension.GroupPointData.fixedDimensionHilbertGroupPointEquiv S n P g Pm Pi T y).family S n P g Pm Pi :=
  Bounded.GroupUniversalFamilyRecovery.boundedFamilyGroupNativeUniversalFamilyIso
    (FixedDimension.GroupParameters.fixedDimensionHilbertMultiplicationPresentation S n P g).embedding
    (FixedDimension.GroupParameters.fixedDimensionHilbertInversionPresentation S n P g).embedding Pm Pi
    (FixedDimension.Family.fixedDimensionHilbertUniversalProjectivePresentation S n P g).quasiProjective
    (fixedDimensionHilbertGroupPointRelativeMap S n P g Pm Pi y)

theorem fixedDimensionHilbertGroupPointFamilyIso_isMonHom :
    letI : GrpObj (FixedDimension.GroupParameters.fixedDimensionHilbertGroupUniversalFamily S n P g Pm Pi) :=
      FixedDimension.GroupParameters.fixedDimensionHilbertGroupUniversalGroupObj S n P g Pm Pi
    letI : GrpObj ((FixedDimension.GroupPointData.fixedDimensionHilbertGroupPointEquiv S n P g Pm Pi T y).family S n P g Pm Pi) :=
      (FixedDimension.GroupPointData.fixedDimensionHilbertGroupPointEquiv S n P g Pm Pi T y).groupObj S n P g Pm Pi
    IsMonHom (fixedDimensionHilbertGroupPointFamilyIso S n P g Pm Pi y).hom :=
  Bounded.GroupUniversalFamilyRecovery.boundedFamilyGroupNativeUniversalFamilyIso_isMonHom
    (FixedDimension.GroupParameters.fixedDimensionHilbertMultiplicationPresentation S n P g).embedding
    (FixedDimension.GroupParameters.fixedDimensionHilbertInversionPresentation S n P g).embedding Pm Pi
    (FixedDimension.Family.fixedDimensionHilbertUniversalProjectivePresentation S n P g).quasiProjective
    (fixedDimensionHilbertGroupPointRelativeMap S n P g Pm Pi y)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Fixed.GroupUniversalRecovery

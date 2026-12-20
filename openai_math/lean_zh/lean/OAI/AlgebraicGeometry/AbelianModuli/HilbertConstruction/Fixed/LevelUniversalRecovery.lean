import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FixedDimension.LevelParameters
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.UniversalFamilyRecovery
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 泛水平结构的恢复 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Fixed.LevelUniversalRecovery

noncomputable section

/-! 由整体满水平 Hilbert 参数概形的一个点可同时恢复
泛阿贝尔族及其具体的泛有序水平结构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable (S : Scheme.{u}) [IsNoetherian S] (n : ℕ) (P : Polynomial ℚ) (g : ℕ) (Pm Pi : Polynomial ℚ)
variable (N : ℕ) [NeZero N]
variable {T : Over S} (y : T ⟶ FixedDimension.LevelParameters.fixedDimensionHilbertFullLevelParameter S n P g Pm Pi N)

def fixedDimensionHilbertFullLevelPointRelativeMap :
    Over.mk ((FixedDimension.LevelParameters.fixedDimensionHilbertFullLevelParameterPointEquiv S n P g Pm Pi N T y).1.left) ⟶
      FixedDimension.LevelParameters.fixedDimensionHilbertFullLevelRelativeParameter S n P g Pm Pi N :=
  (CompositeParameterPoints.compositeParameterPointEquiv (FixedDimension.AbelianParameters.fixedDimensionHilbertAbelianParameter S n P g Pm Pi)
    (FixedDimension.LevelParameters.fixedDimensionHilbertFullLevelRelativeParameter S n P g Pm Pi N) T y).2

def fixedDimensionHilbertFullLevelPointFamilyIso :
    ((FixedDimension.LevelParameters.fixedDimensionHilbertFullLevelUniversalAbelianScheme S n P g Pm Pi N).pullback y.left).scheme ≅
      ((FixedDimension.AbelianParameters.fixedDimensionHilbertUniversalAbelianScheme S n P g Pm Pi).pullback
        (FixedDimension.LevelParameters.fixedDimensionHilbertFullLevelParameterPointEquiv S n P g Pm Pi N T y).1.left).scheme :=
  ((FixedDimension.AbelianParameters.fixedDimensionHilbertUniversalAbelianScheme S n P g Pm Pi).parameterPullbackIso
    (fixedDimensionHilbertFullLevelPointRelativeMap S n P g Pm Pi N y)).symm

instance fixedDimensionHilbertFullLevelPointFamilyIso_isMonHom :
    IsMonHom (fixedDimensionHilbertFullLevelPointFamilyIso S n P g Pm Pi N y).hom :=
  inferInstanceAs (IsMonHom
    ((FixedDimension.AbelianParameters.fixedDimensionHilbertUniversalAbelianScheme S n P g Pm Pi).parameterPullbackIso
      (fixedDimensionHilbertFullLevelPointRelativeMap S n P g Pm Pi N y)).symm.hom)

theorem fixedDimensionHilbertFullLevelPointFamilyIso_level :
    ((FixedDimension.LevelParameters.fixedDimensionHilbertUniversalFullLevel S n P g Pm Pi N).pullback y.left).transport
      (fixedDimensionHilbertFullLevelPointFamilyIso S n P g Pm Pi N y) =
        (FixedDimension.LevelParameters.fixedDimensionHilbertFullLevelParameterPointEquiv S n P g Pm Pi N T y).2 :=
  (FixedDimension.AbelianParameters.fixedDimensionHilbertUniversalAbelianScheme S n P g Pm Pi).universalFullLevel_point N
    (fixedDimensionHilbertFullLevelPointRelativeMap S n P g Pm Pi N y)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Fixed.LevelUniversalRecovery

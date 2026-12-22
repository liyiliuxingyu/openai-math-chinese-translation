import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.IsoOpenChart
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.IsoMorphismProperty
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 恢复同构的参数图 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized

noncomputable section

/-! 表示完整同构函子的任一概形都能在基底的每张坐标图上恢复所构造的拟射影参数空间。由这个实际的同构可得它的局部有限型性和拟紧性。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

variable {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
variable {A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S} {x : S}
variable (C : IsoOpenChart.PolarizedIsoOpenChart A B x) (M : Over S)
variable (e : Family.LevelIsoFunctor.familyLevelIsoFunctor A B ≅ yoneda.obj M)

def IsoOpenChart.PolarizedIsoOpenChart.pullbackParameterIso : (Over.pullback C.inclusion).obj M ≅ C.parameter :=
  yoneda.preimageIso (((Over.mapPullbackAdj C.inclusion).compYonedaIso.app M) ≪≫
    (Functor.isoWhiskerLeft (Over.map C.inclusion).op e).symm ≪≫ C.representation)

include e in
theorem IsoOpenChart.PolarizedIsoOpenChart.pullback_locallyOfFiniteType : LocallyOfFiniteType ((Over.pullback C.inclusion).obj M).hom :=
  (HilbertConstruction.Over.IsoMorphismProperty.overIso_morphismProperty_iff (@LocallyOfFiniteType) (C.pullbackParameterIso M e)).mpr
    C.quasiProjective.some.locallyFiniteType

include e in
theorem IsoOpenChart.PolarizedIsoOpenChart.pullback_quasiCompact : QuasiCompact ((Over.pullback C.inclusion).obj M).hom :=
  (HilbertConstruction.Over.IsoMorphismProperty.overIso_morphismProperty_iff (@QuasiCompact) (C.pullbackParameterIso M e)).mpr
    C.quasiProjective.some.quasiCompact

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized

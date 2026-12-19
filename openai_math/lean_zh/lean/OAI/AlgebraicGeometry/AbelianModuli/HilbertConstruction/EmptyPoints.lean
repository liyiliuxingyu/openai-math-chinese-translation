import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EmptyProjectiveFamilies
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EmptyProjectiveParameters
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Hilbert.RankObstructions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 空参数概形的点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EmptyPoints

noncomputable section

/-! 当数值条件不可能满足时，到实际的空参数概形的映射对任意测试概形上的希尔伯特族进行分类。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {T : Over S} {n N : ℕ} {P : Polynomial ℚ}
variable (hN : HilbertScheme.Presentations.Uniform.FamilyCoordinates.GradedHilbert.uniformHilbertFamilyDegree.{u} n P ≤ N) (hbad : ¬ Generated.RankTests.GeneratedHilbertRankTest n P N)

def relativeHilbertEmptyParameterEquiv :
    RelativeProjective.Families.RelativeProjectiveHilbertFamily T.left n P ≃ (T ⟶ EmptyProjectiveParameters.emptyProjectiveParameter S) where
  toFun F := by
    letI := F.isEmpty_of_failedRankTest hN hbad
    exact EmptyProjectiveParameters.overEmptySourceMap T (EmptyProjectiveParameters.emptyProjectiveParameter S)
  invFun g := by
    letI : IsEmpty T.left := g.left.base.hom.1.isEmpty
    exact EmptyProjectiveFamilies.emptyRelativeProjectiveHilbertFamily n P
  left_inv F := by
    let := F.isEmpty_of_failedRankTest hN hbad
    exact Subsingleton.elim _ _
  right_inv g := by
    let : IsEmpty T.left := g.left.base.hom.1.isEmpty
    exact EmptyProjectiveParameters.overEmptySourceMap_unique _ _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EmptyPoints

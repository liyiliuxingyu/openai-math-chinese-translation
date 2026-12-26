import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.DiagonalFactorization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.FactorizationIdeal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 态射相等的定义理想 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.MorphismEqualityIdeal

noncomputable section

/-! 从固有平坦族到分离族的两个态射相等这一条件有一个具体的定义理想，对每个基变换都给出精确的判别条件。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.CartesianMonoidalCategory

universe u

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X Y : Over S}
variable [IsProper X.hom] [Flat X.hom] [IsSeparated Y.hom] (u v : X ⟶ Y)

def properMorphismEqualityIdeal : S.IdealSheafData := FactorizationIdeal.properFactorizationIdeal (Family.DiagonalFactorization.familyDiagonal Y) (lift u v)

theorem properMorphismEqualityIdeal_test {T : Scheme.{u}} (c : T ⟶ S) :
    (properMorphismEqualityIdeal u v).comap c = ⊥ ↔ (Over.pullback c).map u = (Over.pullback c).map v :=
  (FactorizationIdeal.properFactorizationIdeal_test (Family.DiagonalFactorization.familyDiagonal Y) (lift u v) c).trans
    (Family.DiagonalFactorization.overPullback_equal_iff_diagonal_factorization c u v).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.MorphismEqualityIdeal

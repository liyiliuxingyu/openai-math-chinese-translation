import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.EulerShifts
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.ClassGroup
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EulerPullbackIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同构下线丛类的欧拉示性数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.ClassEulerIsomorphism

noncomputable section

/-! 线丛类的欧拉示性数在系数域上的
实际同构下保持不变。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem lineBundleClassEuler_pullback_overIso
    {k : Type u} [Field k] {X Y : Over (Spec (.of k))} [Y.left.IsSeparated]
    (e : X ≅ Y) (q : Line.Bundles.LineBundle.IsoClass Y.left) :
    EulerShifts.lineBundleClassEuler X.hom (Line.Bundles.LineBundle.pullbackClass e.hom.left q) =
      EulerShifts.lineBundleClassEuler Y.hom q := by
  induction q using Quotient.inductionOn with
  | h L =>
    exact EulerPullbackIso.coefficientEulerCharacteristic_overIso e L (L.pullback e.hom.left) (Iso.refl _)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.ClassEulerIsomorphism

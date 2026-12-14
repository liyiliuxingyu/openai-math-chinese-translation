import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.PushforwardCohomologyFiniteness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CohomologyEulerCharacteristic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 直像与 Euler 示性数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.PushforwardEuler

noncomputable section

/-! 在结构系数作用下，仿射态射的直像保持实际的 Euler 示性数。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem coefficientEulerCharacteristic_affinePushforward
    {K : Type u} [Field K] {X Y : Scheme.{u}} [Y.IsSeparated]
    (f : X ⟶ Y) [IsAffineHom f] (p : Y ⟶ Spec (.of K))
    (M : X.Modules) [M.IsQuasicoherent] :
    CohomologyEulerCharacteristic.coefficientEulerCharacteristic (f ≫ p) M =
      CohomologyEulerCharacteristic.coefficientEulerCharacteristic p ((Scheme.Modules.pushforward f).obj M) := by
  apply finsum_congr
  intro q
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ q * (n : ℤ))
    (PushforwardCohomologyFiniteness.affinePushforwardCohomologyIso f p M q).toLinearEquiv.finrank_eq

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.PushforwardEuler

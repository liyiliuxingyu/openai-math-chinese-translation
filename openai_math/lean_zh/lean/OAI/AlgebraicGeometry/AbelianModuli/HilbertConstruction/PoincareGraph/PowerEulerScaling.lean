import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerEuler
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerMultiplication
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 幂的欧拉示性数的缩放 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerEulerScaling

noncomputable section

/-! 在满水平结构下，图像丛的任一张量幂再取 N² 次张量幂，实际欧拉示性数就乘以 N^(2g)。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u

theorem poincareGraphBundle_tensorPowers_euler_scaling
    {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} [NeZero N]
    {A : Abelian.Schemes.AbelianScheme g (Spec (.of K))} (D : Dual.Data.DualAbelianData A) (level : A.FullLevel N)
    (p : A.scheme ⟶ D.abelian.scheme) [IsMonHom p] (hN : (N : K) ≠ 0) (m : ℕ) :
    CohomologyEulerCharacteristic.coefficientEulerCharacteristic A.scheme.hom
      ((Bundles.poincareGraphBundle D p).tensorPower (m * (N * N))).sheaf =
      (N : ℤ) ^ (2 * g) * CohomologyEulerCharacteristic.coefficientEulerCharacteristic A.scheme.hom
        ((Bundles.poincareGraphBundle D p).tensorPower m).sheaf :=
  (Proper.LineBundleEuler.coefficientEulerCharacteristic_eq_of_sheafIso A.scheme.hom
    (PowerMultiplication.poincareGraphPower_multiplicationIso D p m N)).symm.trans
      (D.fullLevel_multiplication_pullback_euler level ((Bundles.poincareGraphBundle D p).tensorPower m) hN)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerEulerScaling

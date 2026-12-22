import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LevelMultiplication.Euler
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerIsomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 幂与欧拉示性数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerEuler

noncomputable section

/-! 实际的二次倍乘同构表明，取 Poincaré 图像丛的 N² 次张量幂时，欧拉示性数乘以 N^(2g)。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u

theorem poincareGraphBundle_powerSquare_euler
    {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} [NeZero N]
    {A : Abelian.Schemes.AbelianScheme g (Spec (.of K))} (D : Dual.Data.DualAbelianData A) (level : A.FullLevel N)
    (p : A.scheme ⟶ D.abelian.scheme) [IsMonHom p] (hN : (N : K) ≠ 0) :
    CohomologyEulerCharacteristic.coefficientEulerCharacteristic A.scheme.hom ((Bundles.poincareGraphBundle D p).tensorPower (N * N)).sheaf =
      (N : ℤ) ^ (2 * g) * CohomologyEulerCharacteristic.coefficientEulerCharacteristic A.scheme.hom (Bundles.poincareGraphBundle D p).sheaf :=
  (Proper.LineBundleEuler.coefficientEulerCharacteristic_eq_of_sheafIso A.scheme.hom
    (PowerIsomorphism.poincareGraphBundle_multiplication_iso D p N).some).symm.trans
      (D.fullLevel_multiplication_pullback_euler level (Bundles.poincareGraphBundle D p) hN)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerEuler

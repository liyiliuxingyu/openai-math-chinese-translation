import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.Quadratic
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Classes
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 幂同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerIsomorphism

noncomputable section

/-! 二次倍乘律表示为实际的张量幂层之间的同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {K : Type u} [Field K] {g : ℕ} {A : Abelian.Schemes.AbelianScheme g (Spec (.of K))}
variable (D : Dual.Data.DualAbelianData A) (p : A.scheme ⟶ D.abelian.scheme) [IsMonHom p]

theorem poincareGraphBundle_multiplication_iso (n : ℕ) :
    Nonempty (((Bundles.poincareGraphBundle D p).pullback (A.multiplication n).left).sheaf ≅
      ((Bundles.poincareGraphBundle D p).tensorPower (n * n)).sheaf) :=
  Line.Bundles.LineBundle.iso_tensorPower_of_class_eq _ _ (n * n) (Quadratic.poincareGraphBundle_multiplication_class D p n)

theorem poincareGraphBundle_multiplication_isTensorPower (n : ℕ) :
    Tensor.Powers.IsTensorPower (Bundles.poincareGraphBundle D p).sheaf (n * n)
      (((Bundles.poincareGraphBundle D p).pullback (A.multiplication n).left).sheaf) :=
  ((Bundles.poincareGraphBundle D p).tensorPower_isTensorPower (n * n)).of_targetIso
    (poincareGraphBundle_multiplication_iso D p n).some.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerIsomorphism

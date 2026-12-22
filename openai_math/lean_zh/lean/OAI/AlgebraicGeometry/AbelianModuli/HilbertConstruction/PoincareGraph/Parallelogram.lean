import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MultiplicativeBilinearParallelogram
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.PowerIsomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 平行四边形恒等式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.Parallelogram

noncomputable section

/-! Poincaré 图像线丛在任意测试概形的点上满足平行四边形恒等式，该恒等式由实际的张量积层之间的同构给出。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {K : Type u} [Field K] {g : ℕ} {A : Abelian.Schemes.AbelianScheme g (Spec (.of K))}
variable (D : Dual.Data.DualAbelianData A) (p : A.scheme ⟶ D.abelian.scheme) [IsMonHom p]
variable {T : Over (Spec (.of K))}

theorem poincareGraphBundle_parallelogram_class (a b : T ⟶ A.scheme) :
    Line.Bundles.LineBundle.classOf ((Bundles.poincareGraphBundle D p).pullback (a * b).left) *
      Line.Bundles.LineBundle.classOf ((Bundles.poincareGraphBundle D p).pullback (a * b⁻¹).left) =
      Line.Bundles.LineBundle.classOf ((Bundles.poincareGraphBundle D p).pullback a.left) ^ 2 *
        Line.Bundles.LineBundle.classOf ((Bundles.poincareGraphBundle D p).pullback b.left) ^ 2 := by
  have h (c : T ⟶ A.scheme) : Line.Bundles.LineBundle.classOf ((Bundles.poincareGraphBundle D p).pullback c.left) =
      D.poincarePairClass T (c ≫ p) c := Quotient.sound ⟨D.poincareGraphPullbackPairIso p c⟩
  simp only [h, MonObj.mul_comp, GrpObj.inv_comp]
  exact MultiplicativeBilinearParallelogram.multiplicativeBilinear_parallelogram (D.poincarePairClass T) (a ≫ p) (b ≫ p) a b

theorem poincareGraphBundle_parallelogram_iso (a b : T ⟶ A.scheme) :
    Nonempty ((((Bundles.poincareGraphBundle D p).pullback (a * b).left).tensor
      ((Bundles.poincareGraphBundle D p).pullback (a * b⁻¹).left)).sheaf ≅
      ((((Bundles.poincareGraphBundle D p).pullback a.left).tensorPower 2).tensor
        (((Bundles.poincareGraphBundle D p).pullback b.left).tensorPower 2)).sheaf) := by
  have he := poincareGraphBundle_parallelogram_class D p a b
  have ht : Line.Bundles.LineBundle.classOf ((((Bundles.poincareGraphBundle D p).pullback a.left).tensorPower 2).tensor
      (((Bundles.poincareGraphBundle D p).pullback b.left).tensorPower 2)) =
      Line.Bundles.LineBundle.classOf ((Bundles.poincareGraphBundle D p).pullback a.left) ^ 2 *
        Line.Bundles.LineBundle.classOf ((Bundles.poincareGraphBundle D p).pullback b.left) ^ 2 := by
    rw [Line.Bundles.LineBundle.classOf_tensor, Line.Bundles.LineBundle.classOf_tensorPower, Line.Bundles.LineBundle.classOf_tensorPower]
  exact Quotient.exact (he.trans ht.symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PoincareGraph.Parallelogram

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.RelativePicardInjectivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Poincare.TensorNormalization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.PicardSmoothCompatibility
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 乘法同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 对域上的任意测试概形，Poincaré 乘法公式给出一个实际的线丛同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K] {g : ℕ} {A : Abelian.Schemes.AbelianScheme g (Spec (.of K))}

theorem Dual.Data.DualAbelianData.poincareAt_mul_iso_overField (D : Dual.Data.DualAbelianData A)
    {T : Over (Spec (.of K))} (x y : T ⟶ D.abelian.scheme) :
    Nonempty ((D.poincareAt (x * y)).sheaf ≅ ((D.poincareAt x).tensor (D.poincareAt y)).sheaf) := by
  have : IsReduced A.scheme.left := A.reduced_overField
  have : ConnectedSpace A.scheme.left := A.connected_overField
  exact Proper.RelativePicardInjectivity.properField_bundleIso_of_relativePicard_eq A.scheme η[A.scheme].left η[A.scheme].w T
    (D.poincareAt (x * y)) ((D.poincareAt x).tensor (D.poincareAt y))
    (A.familyZeroSection T) (A.familyZeroSection_fst T)
    (D.poincareAt_zeroIso (x * y) ≪≫ (D.poincareAt_tensor_zeroIso x y).symm)
    (D.poincareAt_mul_class_overField x y)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

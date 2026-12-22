import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Poincare.PointNormalization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量积的归一化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 由点给出的归一化 Poincaré 线丛的张量积在零点处仍然归一化。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}

def Dual.Data.DualAbelianData.poincareAt_tensor_zeroIso (D : Dual.Data.DualAbelianData A) {T : Over S}
    (x y : T ⟶ D.abelian.scheme) :
    (((D.poincareAt x).tensor (D.poincareAt y)).pullback (A.familyZeroSection T)).sheaf ≅
      Line.Bundles.structureModule T.left :=
  Line.Bundles.LineBundle.tensorBaseChangeIso (A.familyZeroSection T) (D.poincareAt x) (D.poincareAt y) ≪≫
    Tensor.ProductSheaf.tensorModuleCongr (D.poincareAt_zeroIso x) (D.poincareAt_zeroIso y) ≪≫
    Tensor.ProductSheaf.tensorModuleUnitLeftIso (Line.Bundles.structureModule T.left)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

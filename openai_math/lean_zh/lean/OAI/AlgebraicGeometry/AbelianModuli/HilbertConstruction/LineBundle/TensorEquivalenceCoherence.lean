import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorEquivalence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorCoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量等价与凝聚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorEquivalenceCoherence

noncomputable section

/-! 由已证明的与实际张量积层的比较，正合的线丛张量等价保持凝聚有限型性质。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem lineBundleRightTensor_quasicoherent {X : Scheme.{u}} (L : Line.Bundles.LineBundle X)
    (M : X.Modules) [M.IsQuasicoherent] :
    ((TensorEquivalence.lineBundleRightTensorEquivalence L).functor.obj M).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (TensorEquivalence.lineBundleRightTensorEquivalence_objIso L M).symm (TensorCoherence.tensorModuleRight_lineBundle_quasicoherent M L)

theorem lineBundleRightTensor_finiteType {X : Scheme.{u}} (L : Line.Bundles.LineBundle X)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ((TensorEquivalence.lineBundleRightTensorEquivalence L).functor.obj M).IsFiniteType := by
  have : (Tensor.ProductSheaf.tensorModule M L.sheaf).IsQuasicoherent := TensorCoherence.tensorModuleRight_lineBundle_quasicoherent M L
  have : (Tensor.ProductSheaf.tensorModule M L.sheaf).IsFiniteType := TensorCoherence.tensorModuleRight_lineBundle_finiteType M L
  have : ((TensorEquivalence.lineBundleRightTensorEquivalence L).functor.obj M).IsQuasicoherent :=
    lineBundleRightTensor_quasicoherent L M
  exact Quasicoherent.RestrictionFiniteType.quasicoherent_finiteType_of_iso (TensorEquivalence.lineBundleRightTensorEquivalence_objIso L M).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorEquivalenceCoherence

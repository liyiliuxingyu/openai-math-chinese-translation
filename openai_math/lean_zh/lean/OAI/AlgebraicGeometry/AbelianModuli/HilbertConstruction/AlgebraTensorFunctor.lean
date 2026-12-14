import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.TensorProduct.Maps
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 代数的张量函子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraTensorFunctor

noncomputable section

/-! 通过张量积作标量扩张对交换代数具有函子性。 -/

open _root_.CategoryTheory TensorProduct

universe u

def algebraTensorFunctor (C D : Type u) [CommRing C] [CommRing D] [Algebra C D] :
    CommAlgCat C ⥤ CommAlgCat D where
  obj A := CommAlgCat.of D (D ⊗[C] A)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id D D) f.hom)
  map_id A := by
    apply CommAlgCat.hom_ext
    exact Algebra.TensorProduct.map_id
  map_comp f g := by
    apply CommAlgCat.hom_ext
    exact Algebra.TensorProduct.map_id_comp g.hom f.hom

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraTensorFunctor

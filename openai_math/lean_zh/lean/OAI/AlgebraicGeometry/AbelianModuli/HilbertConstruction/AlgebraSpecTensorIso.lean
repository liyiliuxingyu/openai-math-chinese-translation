import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraSpecPullbackIso
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraTensorFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 代数谱的张量积同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraSpecTensorIso

noncomputable section

/-! 代数经标量扩张后的谱典范地等同于其谱在基上的基变换。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry TensorProduct

universe u

variable (C D : Type u) [CommRing C] [CommRing D] [Algebra C D]

def algebraSpecTensorIso (A : CommAlgCat.{u} C) :
    (algSpec (.of D)).obj (Opposite.op ((AlgebraTensorFunctor.algebraTensorFunctor C D).obj A)) ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap C D)))).obj
      ((algSpec (.of C)).obj (Opposite.op A)) :=
  Over.isoMk (Tensor.ComparisonIso.naturalTensorProjection_isPullback (C := C) (R := D) (A := A)).isoPullback
    (Tensor.ComparisonIso.naturalTensorProjection_isPullback (C := C) (R := D) (A := A)).isoPullback_hom_snd

theorem algebraSpecTensorIso_hom_fst (A : CommAlgCat.{u} C) :
    (algebraSpecTensorIso C D A).hom.left ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap C A)))
        (Spec.map (CommRingCat.ofHom (algebraMap C D))) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := C) (A := D) (B := A)).toRingHom) :=
  (Tensor.ComparisonIso.naturalTensorProjection_isPullback (C := C) (R := D) (A := A)).isoPullback_hom_fst

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraSpecTensorIso

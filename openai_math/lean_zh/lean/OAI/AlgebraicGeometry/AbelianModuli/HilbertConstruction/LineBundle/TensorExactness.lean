import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorEquivalence
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量积的正合性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorExactness

noncomputable section

/-! 与实际线丛取张量积保持模层的短正合列。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem lineBundleTensor_shortExact {X : Scheme.{u}} (L : Line.Bundles.LineBundle X)
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    (S.map (TensorEquivalence.lineBundleTensorEquivalence L).functor).ShortExact :=
  hS.map_of_exact (TensorEquivalence.lineBundleTensorEquivalence L).functor

theorem lineBundleRightTensor_shortExact {X : Scheme.{u}} (L : Line.Bundles.LineBundle X)
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    (S.map (TensorEquivalence.lineBundleRightTensorEquivalence L).functor).ShortExact :=
  hS.map_of_exact (TensorEquivalence.lineBundleRightTensorEquivalence L).functor

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.TensorExactness

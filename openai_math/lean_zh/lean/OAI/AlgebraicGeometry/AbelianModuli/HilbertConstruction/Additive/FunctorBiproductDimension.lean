import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.FunctorFiniteBiproducts
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.FunctorFiniteCoproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 有限双积在函子下的像的维数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.FunctorBiproductDimension

noncomputable section

/-! 对于取值于有限维向量空间范畴的加性函子，有限双积的像的维数等于各分量的像的维数之和。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u v w

theorem additive_functor_biproduct_finrank
    {C : Type v} [Category.{w} C] [Preadditive C]
    {K : Type u} [Field K] (F : C ⥤ ModuleCat.{u} K) [F.Additive]
    {I : Type u} [Fintype I] (M : I → C) [HasBiproduct M]
    (hM : ∀ i, Module.Finite K (F.obj (M i))) :
    Module.finrank K (F.obj (⨁ M)) = ∑ i, Module.finrank K (F.obj (M i)) := by
  let : HasBiproduct (F.obj ∘ M) := HasBiproduct.of_hasProduct (F.obj ∘ M)
  let : ∀ i, Module.Finite K (F.obj (M i)) := hM
  have := FunctorFiniteBiproducts.additive_functor_preserves_finite_biproduct F M
  let e : F.obj (⨁ M) ≅ ModuleCat.of K (∀ i, F.obj (M i)) :=
    F.mapBiproduct M ≪≫ biproduct.isoProduct (F.obj ∘ M) ≪≫ ModuleCat.piIsoPi (F.obj ∘ M)
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_pi_fintype K)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.FunctorBiproductDimension

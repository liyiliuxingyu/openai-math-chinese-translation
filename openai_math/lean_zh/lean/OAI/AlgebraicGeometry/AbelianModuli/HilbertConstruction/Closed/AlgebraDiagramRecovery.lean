import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.AlgebraDiagramDescent
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DescendedTensorIsomorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 代数图表的还原 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.AlgebraDiagramRecovery

noncomputable section

/-! 与系数相容的代数图表通过两次标量扩张还原出同构。 -/

open _root_.CategoryTheory TensorProduct

universe u v w

theorem descended_algebra_diagram_recovery_bijective
    {C R : Type u} [CommRing C] [CommRing R] [Algebra C R]
    {J : Type v} [Category.{w} J] (A B : J ⥤ CommAlgCat.{u} C)
    (φ : A ⋙ AlgebraTensorFunctor.algebraTensorFunctor C R ⟶ B ⋙ AlgebraTensorFunctor.algebraTensorFunctor C R)
    (D : Subalgebra C R)
    (ψ : A ⋙ AlgebraTensorFunctor.algebraTensorFunctor C D ⟶ B ⋙ AlgebraTensorFunctor.algebraTensorFunctor C D)
    (hψ : ∀ i x, Coefficient.TensorMaps.coefficientTensorMap D ((ψ.app i).hom x) =
      (φ.app i).hom (Coefficient.TensorMaps.coefficientTensorMap D x))
    (hφ : ∀ i, Function.Bijective (φ.app i).hom) :
    ∀ i, Function.Bijective ((AlgebraTensorFunctor.algebraTensorFunctor D R).map (ψ.app i)).hom := by
  intro i
  exact DescendedTensorIsomorphisms.descended_tensorMap_bijective D (φ.app i).hom (ψ.app i).hom (hψ i) (hφ i)

theorem algebra_diagram_iterated_recovery_bijective
    {C R : Type u} [CommRing C] [CommRing R] [Algebra C R]
    {J : Type v} [Category.{w} J] {A B : J ⥤ CommAlgCat.{u} C}
    (ψ : A ⟶ B) (D : Subalgebra C R)
    (hψ : ∀ i, Function.Bijective ((AlgebraTensorFunctor.algebraTensorFunctor C R).map (ψ.app i)).hom) :
    ∀ i, Function.Bijective ((AlgebraTensorFunctor.algebraTensorFunctor D R).map
      ((Functor.whiskerRight ψ (AlgebraTensorFunctor.algebraTensorFunctor C D)).app i)).hom := by
  intro i
  exact DescendedTensorIsomorphisms.iterated_tensorMap_bijective D (ψ.app i).hom (hψ i)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.AlgebraDiagramRecovery

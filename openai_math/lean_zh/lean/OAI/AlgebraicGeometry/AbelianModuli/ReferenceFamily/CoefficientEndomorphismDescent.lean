import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.IteratedMaps
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.CoefficientParameterPoint
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 系数族上自同态的下降 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CoefficientEndomorphismDescent.FieldDescent

noncomputable section

/-! 由族的刚性，延展到两个有限系数级上的自同态已经
来自代数闭的基域。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

open OAI.AlgebraicGeometry.AbelianScheme.TateComparison.CoefficientParameterPoint

variable (k B : Type) [Field k] [IsAlgClosed k] [Field B] [Algebra k B]
  {g : ℕ} (A : HilbertConstruction.Abelian.Schemes.AbelianScheme g (Spec (.of k))) (s t : (Finset B)ᵒᵖ)

theorem coefficient_endomorphism_descends_to_base
    (c : (ArithmeticGeometry.Descent.CMVariety.AbelianEndomorphism.twoStageCoefficientFamily k B A s t).scheme ⟶
      (ArithmeticGeometry.Descent.CMVariety.AbelianEndomorphism.twoStageCoefficientFamily k B A s t).scheme) [IsMonHom c] :
    ∃ f : A.scheme ⟶ A.scheme, IsMonHom f ∧
      ArithmeticGeometry.Descent.CMVariety.CoefficientEndomorphismComparison.Abelian.abelianPullbackEndomorphism (A.pullback (ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientBaseMap k B s.unop))
        (ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientBaseMap (ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientAlgebra k B s.unop) B t.unop)
        (ArithmeticGeometry.Descent.CMVariety.CoefficientEndomorphismComparison.Abelian.abelianPullbackEndomorphism A (ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientBaseMap k B s.unop) f) = c := by
  let p := ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientBaseMap k B s.unop
  let h := ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientBaseMap (ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientAlgebra k B s.unop) B t.unop
  let c₀ : ((A.pullback p).pullback h).scheme ⟶ ((A.pullback p).pullback h).scheme := c
  have : IsMonHom c₀ := ‹IsMonHom c›
  have : LocallyOfFiniteType (h ≫ p) := ArithmeticGeometry.Descent.CMVariety.AbelianEndomorphism.twoStageCoefficientBaseMap_locallyFiniteType k B s t
  have : IsIntegral (Spec (.of
      (ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientAlgebra (ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian.finiteCoefficientAlgebra k B s.unop) B t.unop))) := inferInstance
  exact IteratedMaps.FieldDescent.iteratedFamily_endomorphism_descends A p h (AbelianScheme.TateComparison.CoefficientParameterPoint.coefficientParameterPoint B s t) c₀

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CoefficientEndomorphismDescent.FieldDescent

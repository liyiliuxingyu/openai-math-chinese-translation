import OAI.Algebra.Finitistic.Selection.GroupAlgebraPresentation
import OAI.Algebra.Finitistic.Selection.FinitePresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.GroupAlgebraPresentation

/-- 第 2 节中由文稿指定的辅助群构成的复群代数。
稳定的有限模型有 18 个生成元，其中包括三个多余的
对角 W 生成元，它们由定义关系约化为单位元。 -/
def auxiliaryGroupAlgebraEquiv :
    PresentedAlgebra ℂ FinitePresentation.SeedGenerator FinitePresentation.finiteRelators ≃ₐ[ℂ]
      MonoidAlgebra ℂ Presentation.AuxiliaryGroup :=
  (quotientEquiv ℂ FinitePresentation.SeedGenerator FinitePresentation.finiteRelators).trans
    (MonoidAlgebra.domCongr ℂ ℂ FinitePresentation.presentationEquiv)

/-- 将同一显式表示写成多项式等于零的关系。 -/
def auxiliaryGroupAlgebraZeroEquiv :
    (zeroRelations ℂ FinitePresentation.SeedGenerator FinitePresentation.finiteRelators).Quotient ≃ₐ[ℂ]
      MonoidAlgebra ℂ Presentation.AuxiliaryGroup :=
  (zeroQuotientEquiv ℂ FinitePresentation.SeedGenerator FinitePresentation.finiteRelators).trans
    (MonoidAlgebra.domCongr ℂ ℂ FinitePresentation.presentationEquiv)

/-- 第 2 节中 selection 命题的证明所用的 R = ℂ[G] 的有限表示结论。
这里的表示是在非交换含幺代数的范畴中给出的。 -/
theorem auxiliaryGroupAlgebra_hasFinitePresentation :
    HasFinitePresentation ℂ (MonoidAlgebra ℂ Presentation.AuxiliaryGroup) := by
  let := FinitePresentation.auxiliaryGroup_isFinitelyPresented
  exact groupAlgebra_hasFinitePresentation ℂ Presentation.AuxiliaryGroup

/-- 稳定有限模型的正、负字母，共计 36 个代数生成元。 -/
theorem auxiliary_algebra_generator_count :
    Fintype.card (Letter FinitePresentation.SeedGenerator) = 36 := by
  simp [Letter, Fintype.card_prod, FinitePresentation.seedGenerator_card]
end LittleFinitistic.GroupAlgebraPresentation

end

end OAI

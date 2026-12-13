import OAI.Algebra.Finitistic.Selected.SelectedPDBarConsumer
import OAI.Algebra.Finitistic.Selected.SelectedPDResidueProjection
import OAI.Algebra.Finitistic.Selected.SelectedCountCohomology
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 给定原计数直和项到整个 bar 复形的包含映射及其收缩映射，
即可将原生迭代非零这一事实直接转化为投射维数（pd）的界。
原生构造已给出非零同调所在的次数，无须重复证明平移或振幅的结论。 -/
theorem lower_bound_of_surviving_count (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ IsZero (SelectedBaseIterates.object Y r))
    (i : SelectedCountCohomology.count Y r ⟶ PDBarQuotient.baseDerived augmentation (Inflated Y))
    (p : PDBarQuotient.baseDerived augmentation (Inflated Y) ⟶ SelectedCountCohomology.count Y r)
    (hip : i ≫ p = 𝟙 (SelectedCountCohomology.count Y r)) :
    r ≤ projectiveDimension (module Y) := by
  obtain ⟨n,hrn,_,hn⟩ := SelectedCountCohomology.nonzero_degree Y r h
  exact lower_bound_of_base_derived_bar Y _ _ (Iso.refl _) i p hip r n hrn hn
end LittleFinitistic.SelectedPDDetection

end

end OAI

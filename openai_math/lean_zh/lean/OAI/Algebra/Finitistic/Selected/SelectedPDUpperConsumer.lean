import OAI.Algebra.Finitistic.Selected.SelectedPDResidueProjection
import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryDimension
import OAI.Algebra.Finitistic.Dimension.PDResidueBaseBar
import OAI.Algebra.Finitistic.Selected.SelectedCountPDConsumer
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 与 bar 构造给出的导出分裂的源对象之间的精确同构，
该同构保持标量和模作用。 -/
def tensorBarDerivedIso (Y : FiniteSelectionFamily.S.{0}) :
    (DerivedBar.integerQ D).obj
      (DerivedBar.tensorBarComplex ℂ A D (Inflated Y) augmentation) ≅
        PDBarQuotient.baseDerived augmentation (Inflated Y) :=
  (DerivedBar.integerQ D).mapIso
    (DerivedBar.tensorBarIso ℂ A D (Inflated Y) augmentation)

/-- 对于固定的 A 和 Inflated Y，利用已证的 D 的整体维数界可知，
若 D 上的 bar 同调有界，则投射维数有限。 -/
theorem finite_pd_of_bounded_base_bar (Y : FiniteSelectionFamily.S.{0})
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedBar.twoSidedComplex ℂ A D (Inflated Y) augmentation).homology n)) :
    projectiveDimension (module Y) < ⊤ :=
  PDResidueAssociativity.finite_pd_of_bounded_base_bar augmentation (Inflated Y)
    augmentation_surjective augmentation_kernel_square_zero
    SelectedOrdinaryDimension.bound SelectedOrdinaryDimension.left_module h

/-- 若给出的 D 上的 bar 导出分裂具有有界的目标对象，就可据此推出投射维数有限。 -/
theorem finite_pd_of_base_derived_splitting (Y : FiniteSelectionFamily.S.{0})
    (Z : DerivedCategory (ModuleCat.{0} D))
    (e : PDBarQuotient.baseDerived augmentation (Inflated Y) ≅ Z)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj Z)) :
    projectiveDimension (module Y) < ⊤ :=
  PDResidueAssociativity.finite_pd_of_base_derived_iso augmentation (Inflated Y)
    augmentation_surjective augmentation_kernel_square_zero
    SelectedOrdinaryDimension.bound SelectedOrdinaryDimension.left_module Z e h

/-- 直接应用上述结论，此处的源对象正是 bar 构造中 integerQ 的取值。 -/
theorem finite_pd_of_tensor_bar_splitting (Y : FiniteSelectionFamily.S.{0})
    (Z : DerivedCategory (ModuleCat.{0} D))
    (e : (DerivedBar.integerQ D).obj
      (DerivedBar.tensorBarComplex ℂ A D (Inflated Y) augmentation) ≅ Z)
    (h : ∃ b : ℕ, ∀ n, b < n → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj Z)) :
    projectiveDimension (module Y) < ⊤ :=
  finite_pd_of_base_derived_splitting Y Z ((tensorBarDerivedIso Y).symm ≪≫ e) h

/-- 同样，也可以直接对 bar 构造的源对象给出计数直和项的收缩数据。 -/
theorem lower_bound_of_tensor_bar_count (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ IsZero (SelectedBaseIterates.object Y r))
    (i : SelectedCountCohomology.count Y r ⟶ (DerivedBar.integerQ D).obj
      (DerivedBar.tensorBarComplex ℂ A D (Inflated Y) augmentation))
    (p : (DerivedBar.integerQ D).obj
      (DerivedBar.tensorBarComplex ℂ A D (Inflated Y) augmentation) ⟶ SelectedCountCohomology.count Y r)
    (hip : i ≫ p = 𝟙 _) : r ≤ projectiveDimension (module Y) := by
  apply lower_bound_of_surviving_count Y r h (i ≫ (tensorBarDerivedIso Y).hom)
    ((tensorBarDerivedIso Y).inv ≫ p)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hip
end LittleFinitistic.SelectedPDDetection

end

end OAI

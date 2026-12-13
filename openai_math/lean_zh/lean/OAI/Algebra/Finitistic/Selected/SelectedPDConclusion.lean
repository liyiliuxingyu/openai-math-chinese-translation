import OAI.Algebra.Finitistic.Selected.SelectedPDUpperConsumer
import OAI.Algebra.Finitistic.Bar.CountTorBounds
import OAI.Algebra.Finitistic.Selected.SelectedCountExtinction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDConclusion
open SelectedOrdinaryAlgebra SelectedOrdinaryModules
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 典范的换基 Tor 由选定的 bar 复形计算，
与表示该复形时采用哪个相容的域标量作用实例无关。 -/
def baseTorIso (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    ((DerivedBar.Balanced.tensorFunctor augmentation).leftDerived n).obj (module Y) ≅
      (SelectedPDDetection.baseBar Y).homology n :=
  DerivedBar.Balanced.tensorBarHomologyIso augmentation (Inflated Y) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat D) (.down ℕ) n).mapIso
      (DerivedBar.tensorBarIso ℂ A D (Inflated Y) augmentation)

/-- 张量积迭代消没蕴含在同一个固定平方零扩张代数 A 上的投射维数有限。
所需的 bar 复形的界与极小解消判别法均已证明。 -/
theorem finite_pd_of_extinction (Y : FiniteSelectionFamily.S.{0}) (t : ℕ)
    (h : IsZero (SelectedBaseIterates.object Y t)) :
    projectiveDimension (module Y) < ⊤ := by
  apply SelectedPDDetection.finite_pd_of_bounded_base_bar Y
  refine ⟨t * (3 * length + 5), fun n hn => ?_⟩
  have hc := DerivedBar.ParityBridge.baseChangeTor_bounded_of_counts ℂ D X
    (SelectedBaseIterates.input Y) (t * (3 * length + 5))
    (fun r n hn => SelectedCountExtinction.uniform_homology_zero Y t h r (-(n : ℤ))
      (Or.inl (by omega))) n hn
  exact hc.of_iso (baseTorIso Y n).symm

/-- 尚未消没的导出迭代在原计数直和项中给出一个非零同调类，
从而得到文稿中的投射维数下界。 -/
theorem lower_bound_of_survival (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ IsZero (SelectedBaseIterates.object Y r)) :
    (r : WithBot ℕ∞) ≤ projectiveDimension (module Y) := by
  obtain ⟨n,hrn,_,hn⟩ := SelectedCountCohomology.nonzero_degree Y r h
  have hc := DerivedBar.ParityBridge.baseChangeTor_nonzero_of_count ℂ D X
    (SelectedBaseIterates.input Y) r n hn
  apply SelectedPDDetection.lower_bound_of_base_bar Y r n hrn
  intro hz
  exact hc (hz.of_iso (baseTorIso Y n))

/-- 文稿中的投射维数判别法对所选有限维模族给出的两个结论。
无须以任何 bar 比较或投射维数（pd）的界为前提。 -/
theorem detection (Y : FiniteSelectionFamily.S.{0}) :
    (∀ t, IsZero (SelectedBaseIterates.object Y t) → projectiveDimension (module Y) < ⊤) ∧
    (∀ r, ¬ IsZero (SelectedBaseIterates.object Y r) →
      (r : WithBot ℕ∞) ≤ projectiveDimension (module Y)) :=
  ⟨finite_pd_of_extinction Y, lower_bound_of_survival Y⟩
end LittleFinitistic.SelectedPDConclusion

end

end OAI

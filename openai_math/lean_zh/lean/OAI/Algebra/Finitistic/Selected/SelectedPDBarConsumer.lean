import OAI.Algebra.Finitistic.Selected.SelectedPDDetection
import OAI.Algebra.Finitistic.Dimension.PDBaseBarConsumer
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

/-- 同一个固定平方零扩张代数上的双边 bar 复形。 -/
abbrev baseBar (Y : FiniteSelectionFamily.S.{0}) :=
  DerivedBar.twoSidedComplex ℂ A D (Inflated Y) augmentation

/-- 利用典范增广映射，在原生 bar 模型上计算 Tor。 -/
def torIsoBaseBar (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    PDTensor.Tor (k := ℂ) (PDBarQuotient.RightBase augmentation) (module Y) n ≅
      (((ModuleCat.restrictScalars (algebraMap ℂ D)).mapHomologicalComplex _).obj
        (baseBar Y)).homology n :=
  PDBarQuotient.torIsoTwoSided augmentation (Inflated Y) n

theorem lower_bound_of_base_bar (Y : FiniteSelectionFamily.S.{0})
    (r n : ℕ) (hrn : r ≤ n) (h : ¬ IsZero ((baseBar Y).homology n)) :
    r ≤ projectiveDimension (module Y) :=
  PDBarQuotient.lower_bound_of_base_bar augmentation (Inflated Y) r n hrn h

local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 原生构造给出 D-线性的导出分裂及尚未消没的直和项的
上同调。由判别方法得出投射维数的界。 -/
theorem lower_bound_of_base_derived_bar (Y : FiniteSelectionFamily.S.{0})
    (Z T : DerivedCategory (ModuleCat.{0} D))
    (e : PDBarQuotient.baseDerived augmentation (Inflated Y) ≅ Z)
    (i : T ⟶ Z) (p : Z ⟶ T) (hip : i ≫ p = 𝟙 T)
    (r n : ℕ) (hrn : r ≤ n)
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj T)) :
    r ≤ projectiveDimension (module Y) :=
  PDBarQuotient.lower_bound_of_base_derived_retract augmentation (Inflated Y)
    Z T e i p hip r n hrn h
end LittleFinitistic.SelectedPDDetection

end

end OAI

import OAI.Algebra.Finitistic.Selected.SelectedCohomologyVanishing
import OAI.Algebra.Finitistic.Localization.TwoDegreeFormalityNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard HasExt.standard
namespace LittleFinitistic.SelectedTensorSplitting
open SelectedFixedDiagram QuadraticEncoding
variable (N : Type) [AddCommGroup N] [Module ℂ N] [Module (B P) N]

/-- 取值于 B-模范畴的完整固定张量积复形所表示的导出对象。 -/
abbrev object : DerivedCategory (ModuleCat (B P)) := DerivedCategory.Q.obj (SelectedTensor.complex N)

def homologyIso (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat (B P)) n).obj (object N) ≅
      (SelectedTensor.complex N).homology n :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat (B P)) n).app (SelectedTensor.complex N)

/-- 由求值后的代表图式的支撑可推出整个张量积对象在导出范畴中的
上同调支撑范围。 -/
theorem twoDegrees
    (h : ∀ n : ℤ, n ≠ 0 → n ≠ -3 → ∀ v : Fin 3,
      IsZero ((SelectedTensor.source N v).homology n)) :
    DerivedTruncation.TwoDegrees (object N) := by
  intro n hn0 hn3
  exact (homologyIso N n).isZero_iff.mpr
    (SelectedCohomologyVanishing.cohomology_isZero N n (h n hn0 hn3))

/-- 利用完整的模上同调模型和源图式的支撑，
将已证的 B-线性截断分裂应用于所构造的固定张量积。 -/
def split (R : ModuleCat (B P))
    (h0 : (SelectedTensor.complex N).homology 0 ≅ R)
    (h3 : (SelectedTensor.complex N).homology (-3) ≅ R)
    (hz : ∀ n : ℤ, n ≠ 0 → n ≠ -3 → ∀ v : Fin 3,
      IsZero ((SelectedTensor.source N v).homology n)) :
    object N ≅ (DerivedCategory.singleFunctor (ModuleCat (B P)) 0).obj R ⊞
      ((DerivedCategory.singleFunctor (ModuleCat (B P)) 0).obj R)⟦(3 : ℤ)⟧ :=
  TwoDegreeFormality.splitIsoWithModels P (object N) (twoDegrees N hz) R R
    (homologyIso N 0 ≪≫ h0) (homologyIso N (-3) ≪≫ h3)
end LittleFinitistic.SelectedTensorSplitting

end

end OAI

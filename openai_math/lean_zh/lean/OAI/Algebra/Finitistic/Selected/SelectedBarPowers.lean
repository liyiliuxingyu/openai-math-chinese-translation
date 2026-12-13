import OAI.Algebra.Finitistic.Selected.SelectedBarComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedBarPowers
open SelectedOrdinaryAlgebra SelectedBarComparison
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 在所选的第一块导出对象族上，所有幂都与原来的 bar 导出幂相对应。
有关解消、标量、作用与单项复形的各项比较均已证明。 -/
def comparison (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (native.obj^[r]) (SelectedFirstBlockFamily.derived Y) ≅ SelectedBaseIterates.object Y r :=
  (eqToIso (BimoduleTotal.nativeIterate_obj resolution r (SelectedFirstBlockFamily.derived Y))).symm ≪≫
  (BimoduleTotal.nativeIterate resolution r).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat D) 0).app (SelectedBaseIterates.input Y)) ≪≫
  eqToIso (BimoduleTotal.nativeIterate_obj resolution r
    (DerivedCategory.Q.obj (BimoduleTotal.singleInput D (SelectedBaseIterates.input Y)))) ≪≫
  powerIso (SelectedBaseIterates.input Y) r

theorem isZero_iff (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    IsZero ((native.obj^[r]) (SelectedFirstBlockFamily.derived Y)) ↔
      IsZero (SelectedBaseIterates.object Y r) := (comparison Y r).isZero_iff
end LittleFinitistic.SelectedBarPowers

end

end OAI

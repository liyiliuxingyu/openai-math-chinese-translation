import OAI.Algebra.Finitistic.Bimodule.BimoduleShiftedPresentation
import OAI.Algebra.Finitistic.Ordinary.OrdinaryFirstDerivedRetraction
import OAI.Algebra.Finitistic.Ordinary.OrdinaryDerivedIterates
import OAI.Algebra.Finitistic.Selected.SelectedShiftedRealization
import OAI.Algebra.Finitistic.Selected.SelectedBarPowers
import OAI.Algebra.Finitistic.Iteration.FunctorObjectIteration
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace LittleFinitistic.SelectedOrdinaryOrbit
open SelectedOrdinaryAlgebra SelectedFixedDiagram QuadraticEncoding
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)
local instance : HasDerivedCategory.{1} (ModuleCat.{0} (B P)) :=
  HasDerivedCategory.standard (ModuleCat.{0} (B P))

abbrev first := BlockModule.derivedFirst (B P) ((B P) ⊗[ℂ] OrdinarySimulation.ChainAlgebra ℂ length)
abbrev ordinary := SelectedOrdinaryResolution.derived

/-- 原构造中第一块的局部化正是选定的正合膨胀。 -/
def firstIso : first ≅ SelectedFirstBlockFamily.derivedInflation :=
  BlockModule.derivedFirstIso (B P) ((B P) ⊗[ℂ] OrdinarySimulation.ChainAlgebra ℂ length)

def firstStalk (Y : FiniteSelectionFamily.S.{0}) :
    first.obj (FiniteSelectionFamily.derived Y) ≅ SelectedFirstBlockFamily.derived Y :=
  firstIso.app _ ≪≫ SelectedFirstBlockFamily.stalkIso Y

local instance resolution_projective : ∀ n, Module.Projective Dᵐᵒᵖ
    (ComplexTensor.rightTerm ℂ D (BimoduleTotal.right ℂ D SelectedOrdinaryResolution.complex) n) :=
  fun n => SelectedOrdinaryResolution.right_projective n

/-- 两种张量积表示使用同一个 Q_X 和同一个带符号的有限总复形。 -/
def nativeIso : ordinary ≅ SelectedBarComparison.native :=
  BimoduleTotalPresentation.boundedNonpositiveDerivedIso ℂ D SelectedOrdinaryResolution.complex
    SelectedBarComparison.resolution.data length rfl rfl

/-- 原构造中与平移后的 P[b] 作张量积，得到的正是具体的平移选择模型。 -/
def shiftedIso : OrdinarySimulation.shiftedDerivedTensor SelectedRectification.bimodule b length ≅
    SelectedShiftedRealization.G :=
  BimoduleTotalPresentation.shiftedDerivedIso SelectedRectification.bimodule b length
    SelectedShiftedRealization.model rfl rfl

/-- 在所选第一块单项复形上，通常构造的每次迭代都对应于原来的 bar 迭代。 -/
def barPower (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (ordinary.obj^[r]) (SelectedFirstBlockFamily.derived Y) ≅ SelectedBaseIterates.object Y r :=
  functorObjectIteration nativeIso r _ ≪≫ SelectedBarPowers.comparison Y r

/-- 第 5 节的精确偶数次迭代公式。两处表示方式的差异均已通过比较同构处理。 -/
def evenIteration (Y : FiniteSelectionFamily.S.{0}) (j : ℕ) :
    SelectedBaseIterates.object Y (2*j) ≅
      first.obj ((SelectedShiftedRealization.G.obj^[j]) (FiniteSelectionFamily.derived Y)) :=
  (barPower Y (2*j)).symm ≪≫ mapObjectIteration ordinary (firstStalk Y).symm (2*j) ≪≫
    OrdinarySimulation.XResolution.derivedEvenIterate SelectedRectification.bimodule a length b
      endpoints support j (FiniteSelectionFamily.derived Y) ≪≫
    first.mapIso (functorObjectIteration shiftedIso j _)

/-- 对原来的 X 每作两次迭代，结果为零当且仅当原选择过程在相应步数上为零。 -/
theorem isZero_iff (Y : FiniteSelectionFamily.S.{0}) (j : ℕ) :
    IsZero (SelectedBaseIterates.object Y (2*j)) ↔ Subsingleton (selectionIterate Y.val j) :=
  (evenIteration Y j).isZero_iff.trans
    ((BlockModule.derivedFirst_isZero_iff (B P)
      ((B P) ⊗[ℂ] OrdinarySimulation.ChainAlgebra ℂ length) _).trans
        (SelectedShiftedRealization.isZero_iff j Y))

/-- 在同一个固定代数 A 上，给出主定理所需的迭代消没与非消没的一对结论。 -/
theorem extinction (m : ℕ) [NeZero m] :
    IsZero (SelectedBaseIterates.object (FiniteSelectionFamily.test m) (2*m)) ∧
      ¬ IsZero (SelectedBaseIterates.object (FiniteSelectionFamily.test m) (2*m-2)) := by
  constructor
  · exact (isZero_iff (FiniteSelectionFamily.test m) m).mpr (selectionIterate_test_subsingleton m)
  · have hm := NeZero.pos m
    have he : 2*m-2 = 2*(m-1) := by omega
    rw [he]
    intro hz
    exact @not_subsingleton _ (selectionIterate_test_nontrivial m (m-1) (by omega))
      ((isZero_iff (FiniteSelectionFamily.test m) (m-1)).mp hz)
end LittleFinitistic.SelectedOrdinaryOrbit

end

end OAI

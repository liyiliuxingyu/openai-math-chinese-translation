import OAI.Algebra.Finitistic.Selected.SelectedPDDetection
import OAI.Algebra.Finitistic.Dimension.PDResidueProjection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedPDDetection
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

theorem augmentation_surjective : Function.Surjective augmentation :=
  fun d => ⟨TrivSqZeroExt.inl d, rfl⟩

theorem augmentation_kernel_square_zero :
    ∀ a ∈ RingHom.ker augmentation.toRingHom, ∀ b ∈ RingHom.ker augmentation.toRingHom, a*b=0 :=
  fun a ha b hb => PDSquareZero.kernel_square_zero X a b ha hb

/-- 判别法所用的典范剩余模是由右 D-剩余模沿 A → D 膨胀而得的。 -/
def rightResidueEquiv : PDTensor.Residue (A := A) ≃ₗ[Aᵐᵒᵖ]
    PDResidueProjection.InflatedResidue augmentation :=
  PDResidueProjection.rightEquiv augmentation augmentation_surjective augmentation_kernel_square_zero

def residueTorIso (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    PDTensor.Tor (k := ℂ) (PDTensor.Residue (A := A)) (module Y) n ≅
      PDTensor.Tor (k := ℂ) (PDResidueProjection.InflatedResidue augmentation) (module Y) n :=
  PDResidueProjection.torIso augmentation augmentation_surjective augmentation_kernel_square_zero
    (module Y) (SelectedBarResolution.resolution Y) n

theorem pdLE_iff_inflated_D_residueTor (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    HasProjectiveDimensionLE (module Y) n ↔ IsZero
      (PDTensor.Tor (k := ℂ) (PDResidueProjection.InflatedResidue augmentation) (module Y) (n+1)) :=
  (PDTensor.pdLE_iff_residueTor_zero (SelectedMinimalResolution.finiteModule Y) n).trans
    (residueTorIso Y (n+1)).isZero_iff
end LittleFinitistic.SelectedPDDetection

end

end OAI

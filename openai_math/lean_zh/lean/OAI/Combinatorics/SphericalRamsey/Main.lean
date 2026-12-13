import OAI.Combinatorics.SphericalRamsey.Ramsey
import OAI.Combinatorics.SphericalRamsey.CopyInvariant
import OAI.Combinatorics.SphericalRamsey.RealDerivation
import OAI.Combinatorics.SphericalRamsey.Parameter
import OAI.Combinatorics.SphericalRamsey.WitnessCoordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
namespace GrahamSpherical

/-- 用实数环上的同一个导子，可在所有维数中定义避开指定单色构型的着色。 -/
theorem exists_common_derivation_colorings :
    ∃ D : Derivation ℤ ℝ ℝ,
      D parameter = (1 + parameter ^ 2) / 2 ∧
      ∀ n : ℕ, AvoidsCopy witness (energyColor (derivationEnergy (n := n) D)) := by
  obtain ⟨D, hD⟩ := exists_real_derivation parameter
    ((1 + parameter ^ 2) / 2) parameter_transcendental
  exact ⟨D, hD, fun _ => derivationColor_avoids D hD⟩

/-- 对于明确给出的十二点球面构型，在每个正维空间中都有一种五十色着色
可避开其单色副本，故该构型不具有欧氏 Ramsey 性。所有辅助前提均已消去。 -/
theorem full_main : Specification.FullAuthoredResult := by
  obtain ⟨D, _hD, hcolors⟩ := exists_common_derivation_colorings
  apply assemble_full_result witness_ncard witness_subset_sphere
  intro n _hn
  exact ⟨energyColor (derivationEnergy (n := n) D), hcolors n⟩

end GrahamSpherical

end

end OAI

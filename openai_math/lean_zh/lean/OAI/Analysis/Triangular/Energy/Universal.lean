import OAI.Analysis.Triangular.Energy.Gaussian
import OAI.Analysis.Triangular.Energy.Potentials
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
namespace AtomicTriangular
/-- 三角格使每种非负完全单调能量都达到最小值。 -/
theorem universal_energy_minimum (g : ℝ → ℝ) (C : Set Plane)
    (hg : AdmissiblePotential g) (_hC : LocallyFinite C) (hd : DensityOne C) :
    latticeEnergy g ≤ energy g C ∧ latticeEnergy g = energy g A := by
  have hb (α : ℝ) (hα : 0<α) :
      TriangularUniversal.latticeEnergy (TriangularUniversal.gaussPot α)≤
        TriangularUniversal.energy (TriangularUniversal.gaussPot α) C := by
    rw [←latticeEnergy_eq_support]
    exact gaussian_energy_bound hd α hα
  have hu := TriangularUniversal.universal_from_gaussian_bounds hd hb hg
  constructor
  · rw [latticeEnergy_eq_support]
    exact hu.1
  · rw [latticeEnergy_eq_support,A_eq_support]
    exact hu.2
end AtomicTriangular
end

end OAI

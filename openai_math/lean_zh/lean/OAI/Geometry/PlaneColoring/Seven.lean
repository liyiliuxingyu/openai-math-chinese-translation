import OAI.Geometry.PlaneColoring.Assembly
import OAI.Geometry.PlaneColoring.Lattice
import OAI.Geometry.PlaneColoring.Metric
import OAI.Geometry.PlaneColoring.Covering
import OAI.Geometry.PlaneColoring.MeasurableAssembly
import OAI.Geometry.PlaneColoring.MeasurableProper
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem160

/-- 为将指数为七的子格所给出的格点着色推广到平面着色，所需的唯一几何依据
是这个关于覆盖半径的初等命题。 -/
theorem properColoring_seven_of_normalized_cover
    (hcover : ∀ x y : ℝ, ∃ a b : ℤ,
      (x - ((a : ℝ) + (b : ℝ) / 2)) ^ 2 +
        (y - Real.sqrt 3 * b / 2) ^ 2 ≤ (1 / 3 : ℝ)) :
    ProperColoring 7 := by
  apply exists_unit_distance_coloring_of_center_cover
    (fun p : ℤ × ℤ => triangularLattice p.1 p.2)
    (fun p : ℤ × ℤ => SevenLattice.colorFin p.1 p.2) (7 / 15 : ℝ)
  · intro x
    obtain ⟨a, b, hab⟩ := hcover ((5 / 4 : ℝ) * x 0) ((5 / 4 : ℝ) * x 1)
    exact ⟨(a, b), dist_triangularLattice_le_of_coordinates x a b hab⟩
  · norm_num
  · intro i j hij hc
    have hq := SevenLattice.same_color_separation
      (SevenLattice.colorFin_injective_value hc) hij
    have hsep := triangularLattice_dist_gt_two i.1 i.2 j.1 j.2 hq
    linarith

/-- 经典的七色上界，借助三角格的闭覆盖给所有边界点
分配颜色。 -/
theorem properColoring_seven : ProperColoring 7 :=
  properColoring_seven_of_normalized_cover triangular_lattice_cover

/-- 七色构造中的边界点可按可测方式选取归属，
即在可数枚举中选取第一个覆盖该点的中心。 -/
theorem exists_measurable_proper_seven :
    ∃ c : Plane → Fin 7, Measurable c ∧
      ∀ x y : Plane, dist x y = 1 → c x ≠ c y := by
  apply exists_measurable_unit_distance_coloring_of_center_cover
    (fun p : ℤ × ℤ => triangularLattice p.1 p.2)
    (fun p : ℤ × ℤ => SevenLattice.colorFin p.1 p.2) (7 / 15 : ℝ)
  · intro x
    obtain ⟨a, b, hab⟩ := triangular_lattice_cover
      ((5 / 4 : ℝ) * x 0) ((5 / 4 : ℝ) * x 1)
    exact ⟨(a, b), dist_triangularLattice_le_of_coordinates x a b hab⟩
  · norm_num
  · intro i j hij hc
    have hq := SevenLattice.same_color_separation
      (SevenLattice.colorFin_injective_value hc) hij
    have hsep := triangularLattice_dist_gt_two i.1 i.2 j.1 j.2 hq
    linarith

/-- 经典的可测七色构造精确满足
关于点对测度的弱条件。 -/
theorem weakMeasurableColoring_seven : WeakMeasurableColoring 7 := by
  obtain ⟨c, hc, hproper⟩ := exists_measurable_proper_seven
  exact weakMeasurableColoring_of_aemeasurable_proper c hc.aemeasurable hproper

end Problem160

end

end OAI

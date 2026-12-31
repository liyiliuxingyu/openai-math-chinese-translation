import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.OpenChart
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 开子族映射的规律 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.OpenMapLaws

noncomputable section

/-! 具体的开子族及其包含映射组成一个图表。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (k : Type) [CommRing k] (X : Over (Spec (.of (DualNumber k))))

theorem dualFamilyOpenMap_id (V : X.left.Opens) :
    OpenChart.dualFamilyOpenMap k X (le_refl V) = 𝟙 (OpenChart.dualFamilyOpenObject k X V) := by
  have := OpenChart.dualFamilyOpenInclusion_open k X V
  have : Mono (OpenChart.dualFamilyOpenInclusion k X V) := Over.mono_of_mono_left (OpenChart.dualFamilyOpenInclusion k X V)
  apply (cancel_mono (OpenChart.dualFamilyOpenInclusion k X V)).mp
  rw [OpenChart.dualFamilyOpenMap_inclusion, Category.id_comp]

theorem dualFamilyOpenMap_comp {U V W : X.left.Opens} (h : U ≤ V) (j : V ≤ W) :
    OpenChart.dualFamilyOpenMap k X h ≫ OpenChart.dualFamilyOpenMap k X j = OpenChart.dualFamilyOpenMap k X (h.trans j) := by
  have := OpenChart.dualFamilyOpenInclusion_open k X W
  have : Mono (OpenChart.dualFamilyOpenInclusion k X W) := Over.mono_of_mono_left (OpenChart.dualFamilyOpenInclusion k X W)
  apply (cancel_mono (OpenChart.dualFamilyOpenInclusion k X W)).mp
  rw [Category.assoc, OpenChart.dualFamilyOpenMap_inclusion, OpenChart.dualFamilyOpenMap_inclusion, OpenChart.dualFamilyOpenMap_inclusion]

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.OpenMapLaws

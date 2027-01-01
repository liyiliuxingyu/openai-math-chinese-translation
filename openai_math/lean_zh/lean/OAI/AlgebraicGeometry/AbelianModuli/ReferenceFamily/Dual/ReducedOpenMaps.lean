import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualOpen.Product
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 约化开子概形之间的映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ReducedOpenMaps

noncomputable section

/-! 实际族的开子概形之间的包含映射在原复基概形上
诱导相应约化开子概形之间的典范包含映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

variable (X : Over Foundations.Scheme.ProjectiveSpace.complexBase) {U V : (LieRanks.dualNumberTest ℂ ⊗ X).left.Opens} (h : V ≤ U)

def dualReducedOpenMap : DualOpen.Product.dualReducedOpenOver X V ⟶ DualOpen.Product.dualReducedOpenOver X U :=
  Over.homMk (X.left.homOfLE ((RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left.preimage_mono h)) (by
    change (X.left.homOfLE _ ≫ ((RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left ⁻¹ᵁ U).ι) ≫ X.hom = _
    rw [Scheme.homOfLE_ι]
    rfl)

theorem dualReducedOpenMap_inclusion :
    dualReducedOpenMap X h ≫ DualOpen.Product.dualReducedOpenInclusion X U = DualOpen.Product.dualReducedOpenInclusion X V := by
  apply Over.OverMorphism.ext
  exact Scheme.homOfLE_ι X.left ((RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left.preimage_mono h)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ReducedOpenMaps

import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ReductionOpens
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 约化相同的映射的开子概形方块 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EqualReductionOpenSquares

noncomputable section

/-! 从实际的对偶数乘积出发且约化相同的映射在底层点上的作用相同，
各开集的逆像也相同。这里构造它们在
每个公共开子概形方块上的限制。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

variable (X : Over Foundations.Scheme.ProjectiveSpace.complexBase) {Y : Scheme.{0}}
    (f g : (LieRanks.dualNumberTest ℂ ⊗ X).left ⟶ Y)
    (h : (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left ≫ f = (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left ≫ g)

include h in
theorem equalDualReduction_point (x : (LieRanks.dualNumberTest ℂ ⊗ X).left) : f x = g x := by
  obtain ⟨y, rfl⟩ := (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction_surjective X).surj x
  exact congrArg (fun a : X.left ⟶ Y => a y) h

include h in
theorem equalDualReduction_preimage (U : Y.Opens) : f ⁻¹ᵁ U = g ⁻¹ᵁ U := by
  ext x
  change f x ∈ U ↔ g x ∈ U
  rw [equalDualReduction_point X f g h]

def equalDualReductionOpenMap (U : Y.Opens) : (g ⁻¹ᵁ U).toScheme ⟶ U.toScheme :=
  f.resLE U (g ⁻¹ᵁ U) (equalDualReduction_preimage X f g h U).ge

theorem equalDualReductionOpenMap_square (U : Y.Opens) :
    equalDualReductionOpenMap X f g h U ≫ U.ι = (g ⁻¹ᵁ U).ι ≫ f :=
  f.resLE_comp_ι _

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EqualReductionOpenSquares

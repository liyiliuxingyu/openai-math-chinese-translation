import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentFiniteTypeSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Quasicoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 线丛的截面的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的线丛是有限型的，且其在每个仿射开集上的截面在该开集的函数环上构成有限生成模。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (L : Line.Bundles.LineBundle X)

theorem Line.Bundles.LineBundle.isFiniteType : L.sheaf.IsFiniteType := by
  refine { exists_localGeneratorsData := ⟨L.localPresentationData.localGeneratorsData, ?_⟩ }
  constructor
  intro x
  exact (L.localPresentationData_isFinite.isFinite_presentation x).isFiniteType_generators

theorem Line.Bundles.LineBundle.affineOpen_sections_finite (U : X.affineOpens) :
    Module.Finite Γ(X, U.1) Γ(L.sheaf, U.1) := by
  have := L.isQuasicoherent
  have := L.isFiniteType
  exact Affine.QuasicoherentFiniteTypeSections.affineOpen_quasicoherent_finiteType_sections_finite L.sheaf U

theorem Line.Bundles.LineBundle.affine_sections_finite [IsAffine X] : Module.Finite Γ(X, ⊤) Γ(L.sheaf, ⊤) :=
  L.affineOpen_sections_finite ⟨⊤, isAffineOpen_top X⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

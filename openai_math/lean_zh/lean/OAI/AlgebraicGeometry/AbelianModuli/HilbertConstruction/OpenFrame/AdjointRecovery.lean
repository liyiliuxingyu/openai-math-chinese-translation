import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenFrame.AdjointLift
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenFrame.PullbackGenerators
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 由伴随恢复映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenFrame.AdjointRecovery

noncomputable section

/-! 由伴随下的标架像粘合而成的映射可恢复给定的到直像层的映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {ι : Type u} {U : ι → Y.Opens} (D : Transitions.OpenFrameTransitions U) (f : X ⟶ Y)
variable (hU : ∀ y : Y, ∃ i, y ∈ U i)
variable {N : X.Modules} (β : ModuleSheaf.openFrameModuleSheaf D ⟶ (Scheme.Modules.pushforward f).obj N)

theorem openFrameAdjointLift_spec :
    PullbackSheafMap.openFramePullbackAdjoint D f ≫ (Scheme.Modules.pushforward f).map (AdjointLift.openFrameAdjointLift D f hU β) = β := by
  apply Module.BasisIsomorphisms.moduleMap_eq_of_basis (Module.OpenMapGluing.subordinateOpenBasis U) (Module.OpenMapGluing.subordinateOpenBasis_isBasis U hU)
  intro V
  obtain ⟨i, hi⟩ := V.property
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨r, rfl⟩ := (LocalFreeness.openFrameLocalEquiv D V.val i hi).surjective x
  have hg := PullbackGenerators.openFrameSectionPullback_generator D f V.val i hi r
  have hl := AdjointLift.openFrameAdjointLift_generator D f hU β (f ⁻¹ᵁ V.val) i
    ((TopologicalSpace.Opens.map f.base).monotone hi) (f.app V.val r)
  have hv := AdjointLift.adjointFrameImage_preimage D f β V.val i hi
  exact (congrArg ((AdjointLift.openFrameAdjointLift D f hU β).app (f ⁻¹ᵁ V.val)) hg).trans
    (hl.trans ((congrArg (fun a : Γ(N, f ⁻¹ᵁ V.val) => f.app V.val r • a) hv).trans
      (AdjointFrameCompatibility.adjointFrameGenerator_scalar D f β V.val i hi r).symm))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenFrame.AdjointRecovery

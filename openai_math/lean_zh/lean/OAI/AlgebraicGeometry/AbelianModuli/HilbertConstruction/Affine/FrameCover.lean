import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.Frames
import Mathlib.AlgebraicGeometry.Morphisms.Separated
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 标架覆盖 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
各自带有线丛具体标架的有限仿射谱覆盖。
在分离概形上，它们两两纤维积给出的交叠也是仿射的。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.TopologicalSpace

universe u

variable {X Y : Scheme.{u}}

/-- 从仿射概形到分离概形的态射是仿射的。 -/
theorem Affine.FrameCover.affine_source_morphism_affine (f : Y ⟶ X) [IsAffine Y] [X.IsSeparated] :
    IsAffineHom f := by
  have : IsAffineHom (f ≫ terminal.from X) := inferInstance
  exact IsAffineHom.of_comp f (terminal.from X)

/-- 分离概形的仿射谱覆盖中，两两交叠是仿射的。 -/
theorem Affine.FrameCover.affineCover_overlap_affine [X.IsSeparated] (C : X.AffineOpenCover)
    (i j : C.I₀) : IsAffine (pullback (C.f i) (C.f j)) := by
  have : IsAffineHom (C.f i) := Affine.FrameCover.affine_source_morphism_affine (C.f i)
  infer_instance

/-- 拟紧概形上的线丛容许一个有限仿射谱覆盖，
在每个覆盖概形上都有具体的标架。 -/
theorem Line.Bundles.LineBundle.exists_finite_affine_frame_cover (L : Line.Bundles.LineBundle X) [CompactSpace X] :
    ∃ C : Scheme.AffineOpenCover.{0} X,
      Finite C.I₀ ∧ ∀ i, Nonempty ((Scheme.Modules.pullback (C.f i)).obj L.sheaf ≅
        Line.Bundles.structureModule (Spec (C.X i))) := by
  obtain ⟨k, U, ha, he, hcover⟩ := L.exists_finite_affine_frames
  have hU : IsOpenCover U := by
    rw [IsOpenCover]
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr (hcover x)
  let C := Scheme.AffineOpenCover.ofIsOpenCover U hU ha
  refine ⟨C, inferInstanceAs (Finite (Fin k)), fun i => ⟨?_⟩⟩
  exact (Scheme.Modules.pullbackComp (ha i).isoSpec.inv (U i).ι).symm.app L.sheaf ≪≫
    (Scheme.Modules.pullback (ha i).isoSpec.inv).mapIso (he i).some ≪≫
    Line.Bundles.structureModulePullbackIso (ha i).isoSpec.inv

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

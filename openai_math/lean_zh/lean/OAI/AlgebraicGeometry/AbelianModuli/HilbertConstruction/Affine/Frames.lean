import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Quasicoherence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.LineBundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 标架 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 仿射局部标架、有限标架覆盖以及限制下的拟凝聚性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (L : Line.Bundles.LineBundle X)

/-- 线丛的拟凝聚性也适用于开子概形上的
具体限制函子。 -/
theorem Line.Bundles.LineBundle.restrict_isQuasicoherent (f : Y ⟶ X) [IsOpenImmersion f] :
    (L.sheaf.restrict f).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback f).app L.sheaf).symm
    (L.pullback f).isQuasicoherent

/-- 每一点都有一个仿射邻域，线丛在其上平凡。 -/
theorem Line.Bundles.LineBundle.exists_affine_frame (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L.sheaf ≅ Line.Bundles.structureModule U.toScheme) := by
  obtain ⟨V, hxV, ⟨e⟩⟩ := L.locallyTrivial x
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  exact ⟨U, hxU, hU, ⟨L.frameRestrict hUV e⟩⟩

/-- 在拟紧概形上，有限多个仿射标架就已足够。 -/
theorem Line.Bundles.LineBundle.exists_finite_affine_frames [CompactSpace X] :
    ∃ (k : ℕ) (U : Fin k → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧
      (∀ i, Nonempty ((Scheme.Modules.pullback (U i).ι).obj L.sheaf ≅
        Line.Bundles.structureModule (U i).toScheme)) ∧
      ∀ x : X, ∃ i, x ∈ U i := by
  classical
  choose U hx hU e using L.exists_affine_frame
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let a := Fintype.equivFin t
  refine ⟨Fintype.card t, fun i => U (a.symm i).val, fun i => hU _, fun i => e _, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  refine ⟨a ⟨y, hy⟩, ?_⟩
  have he : (a.symm (a ⟨y, hy⟩)).val = y := congrArg Subtype.val (a.symm_apply_apply ⟨y, hy⟩)
  exact (congrArg (fun z => x ∈ U z) he).mpr hxy

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

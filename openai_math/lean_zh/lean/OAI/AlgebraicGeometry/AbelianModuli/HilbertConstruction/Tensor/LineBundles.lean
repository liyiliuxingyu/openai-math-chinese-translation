import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 线丛 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的代数线丛的张量积。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- 平凡化在任一更小的开子概形上仍为平凡化。 -/
def Line.Bundles.LineBundle.frameRestrict (L : Line.Bundles.LineBundle X) {U V : X.Opens} (h : U ≤ V)
    (e : (Scheme.Modules.pullback V.ι).obj L.sheaf ≅ Line.Bundles.structureModule V.toScheme) :
    (Scheme.Modules.pullback U.ι).obj L.sheaf ≅ Line.Bundles.structureModule U.toScheme :=
  (Scheme.Modules.pullbackCongr (X.homOfLE_ι h).symm).app L.sheaf ≪≫
    (Scheme.Modules.pullbackComp (X.homOfLE h) V.ι).symm.app L.sheaf ≪≫
      (Scheme.Modules.pullback (X.homOfLE h)).mapIso e ≪≫ Line.Bundles.structureModulePullbackIso (X.homOfLE h)

/-- 局部自由秩一层的张量积仍是线丛。 -/
def Line.Bundles.LineBundle.tensor (L M : Line.Bundles.LineBundle X) : Line.Bundles.LineBundle X where
  sheaf := Tensor.ProductSheaf.tensorModule L.sheaf M.sheaf
  locallyTrivial x := by
    obtain ⟨U, hxU, ⟨e⟩⟩ := L.locallyTrivial x
    obtain ⟨V, hxV, ⟨f⟩⟩ := M.locallyTrivial x
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩, ⟨?_⟩⟩
    exact Tensor.ProductBaseChange.tensorModulePullbackIso (U ⊓ V).ι L.sheaf M.sheaf ≪≫
      Tensor.ProductSheaf.tensorModuleCongr (L.frameRestrict inf_le_left e) (M.frameRestrict inf_le_right f) ≪≫
        Tensor.ProductSheaf.tensorModuleUnitLeftIso (Line.Bundles.structureModule (U ⊓ V).toScheme)

/-- 线丛类的张量积不依赖于代表元的选取。 -/
def Line.Bundles.LineBundle.tensorClass (q r : Line.Bundles.LineBundle.IsoClass X) : Line.Bundles.LineBundle.IsoClass X :=
  Quotient.liftOn₂ q r (fun L M => Line.Bundles.LineBundle.classOf (L.tensor M)) (by
    intro L L' M M' ⟨e⟩ ⟨f⟩
    exact Quotient.sound ⟨Tensor.ProductSheaf.tensorModuleCongr e f⟩)

theorem Line.Bundles.LineBundle.tensorClass_comm (q r : Line.Bundles.LineBundle.IsoClass X) : Line.Bundles.LineBundle.tensorClass q r = Line.Bundles.LineBundle.tensorClass r q := by
  induction q using Quotient.inductionOn with
  | h L =>
    induction r using Quotient.inductionOn with
    | h M => exact Quotient.sound ⟨Tensor.ProductSheaf.tensorModuleCommIso L.sheaf M.sheaf⟩

@[simp]
theorem Line.Bundles.LineBundle.tensorClass_trivial_left (q : Line.Bundles.LineBundle.IsoClass X) : Line.Bundles.LineBundle.tensorClass (Line.Bundles.LineBundle.trivialClass X) q = q := by
  induction q using Quotient.inductionOn with
  | h L => exact Quotient.sound ⟨Tensor.ProductSheaf.tensorModuleUnitLeftIso L.sheaf⟩

@[simp]
theorem Line.Bundles.LineBundle.tensorClass_trivial_right (q : Line.Bundles.LineBundle.IsoClass X) : Line.Bundles.LineBundle.tensorClass q (Line.Bundles.LineBundle.trivialClass X) = q :=
  (Line.Bundles.LineBundle.tensorClass_comm _ _).trans (Line.Bundles.LineBundle.tensorClass_trivial_left q)

/-- 张量积的限制等于各限制的张量积。 -/
def Line.Bundles.LineBundle.tensorPullbackIso (f : X ⟶ Y) [IsOpenImmersion f] (L M : Line.Bundles.LineBundle Y) :
    ((L.tensor M).pullback f).sheaf ≅ ((L.pullback f).tensor (M.pullback f)).sheaf :=
  Tensor.ProductBaseChange.tensorModulePullbackIso f L.sheaf M.sheaf

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

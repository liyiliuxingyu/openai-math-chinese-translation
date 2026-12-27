import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Units
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 标架 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Frames

noncomputable section

/-! 非消失开集上的实际截面标架以及截面之间的正则比值。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {L : X.Modules}

/-- 一个截面是整体标架当且仅当它的非消失开集是整个概形。 -/
theorem isIso_iff_sectionNonvanishing_eq_top (s : Line.Bundles.structureModule X ⟶ L) :
    IsIso s ↔ Ample.LineBundles.sectionNonvanishing s = ⊤ := by
  constructor
  · intro hs
    let := hs
    exact Ample.LineBundles.sectionNonvanishing_of_isIso s
  · intro hs
    apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally s
    intro x
    have hx : x ∈ Ample.LineBundles.sectionNonvanishing s := hs.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨U, hU, hxU⟩ := TopologicalSpace.Opens.mem_sSup.mp hx
    change X.Opens at U
    exact ⟨U, hxU, (Nonvanishing.isIso_pullbackSection_iff U.ι s).mp hU⟩

/-- 截面在它的整个非消失开集上确实可逆。 -/
instance pullbackSection_nonvanishing_isIso (s : Line.Bundles.structureModule X ⟶ L) :
    IsIso (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι s) := by
  apply (isIso_iff_sectionNonvanishing_eq_top _).mpr
  rw [Nonvanishing.sectionNonvanishing_pullback]
  ext x
  change (Ample.LineBundles.sectionNonvanishing s).ι x ∈ Ample.LineBundles.sectionNonvanishing s ↔ True
  exact iff_true_intro x.property

/-- 截面在其非消失开集上给出的典范标架。 -/
def sectionFrameIso (s : Line.Bundles.structureModule X ⟶ L) :
    Line.Bundles.structureModule (Ample.LineBundles.sectionNonvanishing s).toScheme ≅
      (Scheme.Modules.pullback (Ample.LineBundles.sectionNonvanishing s).ι).obj L :=
  asIso (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι s)

/-- 在 s 的非消失开集上，将另一个截面除以标架 s。 -/
def sectionRatioEnd (s t : Line.Bundles.structureModule X ⟶ L) :
    End (Line.Bundles.structureModule (Ample.LineBundles.sectionNonvanishing s).toScheme) :=
  Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t ≫ (sectionFrameIso s).inv

/-- 两个截面的商在分母不消失处是正则函数。 -/
def sectionRatio (s t : Line.Bundles.structureModule X ⟶ L) : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤) :=
  (sectionRatioEnd s t).app ⊤ (1 : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤))

/-- 将所得的商乘以分母标架就得到分子。 -/
theorem sectionRatioEnd_frame (s t : Line.Bundles.structureModule X ⟶ L) :
    sectionRatioEnd s t ≫ (sectionFrameIso s).hom =
      Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t := by
  simp only [sectionRatioEnd, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp]
theorem sectionRatioEnd_self (s : Line.Bundles.structureModule X ⟶ L) : sectionRatioEnd s s = 𝟙 _ :=
  (sectionFrameIso s).hom_inv_id

@[simp]
theorem sectionRatio_self (s : Line.Bundles.structureModule X ⟶ L) : sectionRatio s s = 1 := by
  change (sectionRatioEnd s s).app ⊤ (1 : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤)) = _
  rw [sectionRatioEnd_self]
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Frames

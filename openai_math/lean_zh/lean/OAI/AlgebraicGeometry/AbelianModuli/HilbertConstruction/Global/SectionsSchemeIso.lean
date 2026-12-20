import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.GlobalSectionsPushforward
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.ModuleValues
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 概形同构与截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.SectionsSchemeIso

noncomputable section

/-! 沿同构作拉回保持实际的整体截面及其在结构系数环上的模结构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R]

def schemeGlobalSectionsPullbackIso (f : X ⟶ Y) [IsIso f] (p : Y ⟶ Spec (.of R)) (M : Y.Modules) :
    (Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor p).obj M ≃ₗ[R]
      (Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor (f ≫ p)).obj ((Scheme.Modules.pullback f).obj M) := by
  let α := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  have hU : (⊤ : Y.Opens) ≤ f.opensRange := by
    intro y _
    exact f.homeomorph.surjective y
  have : IsIso (α.app ⊤) := OpenPullback.ModuleValues.openPullbackUnit_app_isIso f M ⊤ hU
  have : IsIso ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor p).map α) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (α.app ⊤))
  exact (asIso ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor p).map α)).toLinearEquiv.trans
    (Coefficient.GlobalSectionsPushforward.schemeGlobalSectionsPushforwardIso f p ((Scheme.Modules.pullback f).obj M))

def schemeGlobalSectionsCongr (f : X ⟶ Y) [IsIso f] (p : Y ⟶ Spec (.of R))
    {M : Y.Modules} {L : X.Modules} (e : (Scheme.Modules.pullback f).obj M ≅ L) :
    (Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor p).obj M ≃ₗ[R] (Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor (f ≫ p)).obj L :=
  (schemeGlobalSectionsPullbackIso f p M).trans (Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsIso (f ≫ p) e)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.SectionsSchemeIso

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntegralLineBundleRestrictions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 单位映射的单射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 对于整概形，限制到非空开集时，线丛拉回的典范单位映射在整体截面上是单射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem Line.Bundles.LineBundle.openPullbackUnit_top_injective {X : Scheme.{u}} [IsIntegral X]
    (L : Line.Bundles.LineBundle X) (U : X.Opens) [Nonempty U] :
    Function.Injective (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app L.sheaf).app ⊤) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app L.sheaf
  have hu : U ≤ U.ι.opensRange := by rw [U.opensRange_ι]
  have : IsIso (η.app U) := OpenPullback.ModuleValues.openPullbackUnit_app_isIso U.ι L.sheaf U hu
  intro s t hst
  apply L.restriction_injective (show U ≤ ⊤ from le_top)
  apply (ConcreteCategory.bijective_of_isIso (η.app U)).injective
  exact (ConcreteCategory.congr_hom (η.mapPresheaf.naturality U.leTop.op) s).trans
    ((congrArg (fun z => ((Scheme.Modules.pushforward U.ι).obj
      ((Scheme.Modules.pullback U.ι).obj L.sheaf)).presheaf.map U.leTop.op z) hst).trans
        (ConcreteCategory.congr_hom (η.mapPresheaf.naturality U.leTop.op) t).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

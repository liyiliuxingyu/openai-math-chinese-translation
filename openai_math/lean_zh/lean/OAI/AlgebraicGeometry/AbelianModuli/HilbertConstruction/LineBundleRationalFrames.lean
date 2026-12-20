import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.InverseSectionFrames
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.UnitRight
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛的有理标架 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundleRationalFrames

noncomputable section

/-! 在域上的连通既约固有概形上，若平凡线丛的截面在一个有理点处是标架，则它是整体标架。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem trivialLineBundle_section_isIso_of_rationalFiber
    {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [UniversallyClosed p] [IsReduced X] [ConnectedSpace X]
    (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _)
    (L : Line.Bundles.LineBundle X) (e : L.sheaf ≅ Line.Bundles.structureModule X)
    (s : Line.Bundles.structureModule X ⟶ L.sheaf) [IsIso (Ample.LineBundles.pullbackSection x s)] : IsIso s := by
  let M := Line.Bundles.LineBundle.trivial X
  let t : Line.Bundles.structureModule X ⟶ M.sheaf := 𝟙 _
  have : IsIso (Ample.LineBundles.pullbackSection x t) := by
    apply (Section.Nonvanishing.isIso_pullbackSection_iff x t).mpr
    change IsIso ((Scheme.Modules.pullback x).map (𝟙 (Line.Bundles.structureModule X)))
    infer_instance
  let e' : (L.tensor M).sheaf ≅ Line.Bundles.structureModule X := Tensor.UnitRight.tensorModuleUnitRightIso L.sheaf ≪≫ e
  exact (Tensor.InverseSectionFrames.tensorInverse_sections_frames_of_rationalFiber p x hx L M e' s t).1

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundleRationalFrames

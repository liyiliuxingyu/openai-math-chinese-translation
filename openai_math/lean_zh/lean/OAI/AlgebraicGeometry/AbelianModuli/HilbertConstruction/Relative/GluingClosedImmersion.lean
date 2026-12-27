import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 闭浸入的粘合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.GluingClosedImmersion

noncomputable section

/-! 各图到环境概形的相容闭嵌入粘合成到该概形的一个闭浸入。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem relativeGluing_toBase_closed
    {S : Scheme.{u}} (U : S.OpenCover) [Category U.I₀] [U.LocallyDirected]
    [Quiver.IsThin U.I₀] [Small.{u} U.I₀] (d : U.RelativeGluingData)
    [∀ i, IsClosedImmersion (d.natTrans.app i)] : IsClosedImmersion d.toBase := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) U).mpr
  intro i
  let H := (d.isPullback_natTrans_ι_toBase i).flip
  have hc : IsClosedImmersion (H.isoPullback.inv ≫ d.natTrans.app i) := IsClosedImmersion.comp _ _
  have he : H.isoPullback.inv ≫ d.natTrans.app i = U.pullbackHom d.toBase i := H.isoPullback_inv_snd
  exact (congrArg IsClosedImmersion he).mp hc

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.GluingClosedImmersion

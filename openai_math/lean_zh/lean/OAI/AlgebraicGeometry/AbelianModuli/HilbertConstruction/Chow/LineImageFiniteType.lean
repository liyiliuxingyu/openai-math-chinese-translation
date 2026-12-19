import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IntegralImageFiniteType
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow.LineQuasicoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 线丛的直像为有限型 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow

noncomputable section

/-! 实际的 Chow 改造上的线丛在原诺特概形上的直像是有限型拟凝聚层。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [IsProper f]

theorem Modification.ChowModification.Model.lineBundlePushforward_finiteType (D : Modification.ChowModification.Model f) (L : Line.Bundles.LineBundle D.scheme) :
    ((Scheme.Modules.pushforward D.projection).obj L.sheaf).IsFiniteType := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsIntegral D.scheme := D.integral
  have : IsProper D.projection := D.proper
  have : Surjective D.projection := D.surjective
  exact Proper.IntegralImageFiniteType.proper_surjective_integral_lineBundle_directImage_finiteType D.projection L

theorem Modification.ChowModification.Model.amplePowerPushforward_finiteType (D : Modification.ChowModification.Model f) (n : ℕ) :
    ((Scheme.Modules.pushforward D.projection).obj (D.ampleLineBundle.tensorPower n).sheaf).IsFiniteType :=
  D.lineBundlePushforward_finiteType (D.ampleLineBundle.tensorPower n)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow

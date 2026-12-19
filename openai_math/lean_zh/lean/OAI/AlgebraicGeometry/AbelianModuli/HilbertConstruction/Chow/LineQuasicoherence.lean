import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.LineBundleImage
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow.GenericLine
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 线丛的拟凝聚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow

noncomputable section

/-! Chow 模型上的实际线丛在原概形上的直像是拟凝聚层。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}

theorem Modification.ChowModification.Model.lineBundlePushforward_quasicoherent (D : Modification.ChowModification.Model f) (L : Line.Bundles.LineBundle D.scheme) :
    ((Scheme.Modules.pushforward D.projection).obj L.sheaf).IsQuasicoherent := by
  have : IsProper D.projection := D.proper
  exact Proper.LineBundleImage.proper_lineBundle_directImage_quasicoherent D.projection L

theorem Modification.ChowModification.Model.amplePowerPushforward_quasicoherent (D : Modification.ChowModification.Model f) (n : ℕ) :
    ((Scheme.Modules.pushforward D.projection).obj (D.ampleLineBundle.tensorPower n).sheaf).IsQuasicoherent :=
  D.lineBundlePushforward_quasicoherent (D.ampleLineBundle.tensorPower n)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow

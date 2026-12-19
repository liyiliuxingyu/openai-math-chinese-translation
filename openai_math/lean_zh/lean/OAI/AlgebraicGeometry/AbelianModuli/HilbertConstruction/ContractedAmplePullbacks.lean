import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.AmpleTriviality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PointLineBundleTriviality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.AffinePullback
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 丰沛拉回与收缩 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ContractedAmplePullbacks

noncomputable section

/-! 若一个固有、既约、连通的检验概形经仿射态射映入一个拉回线丛丰沛的概形，且相应复合映射将其收缩，则该检验概形只能是一个点。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}
variable (p : X ⟶ Spec (.of K)) [UniversallyClosed p] [IsReduced X] [ConnectedSpace X]
variable (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _)

def contractedBundlePullbackIso (f : Y ⟶ Z) (u : X ⟶ Y) (a : Spec (.of K) ⟶ Z)
    (h : u ≫ f = p ≫ a) (L : Line.Bundles.LineBundle Z) :
    ((L.pullback f).pullback u).sheaf ≅ Line.Bundles.structureModule X :=
  (Scheme.Modules.pullbackComp u f).app L.sheaf ≪≫
    (Scheme.Modules.pullbackCongr h).app L.sheaf ≪≫
    (Scheme.Modules.pullbackComp p a).symm.app L.sheaf ≪≫
    (Scheme.Modules.pullback p).mapIso (L.pullback a).trivialization_of_subsingleton ≪≫
    Line.Bundles.structureModulePullbackIso p

include x hx in
theorem contracted_ample_pullback_isIso (f : Y ⟶ Z) (u : X ⟶ Y) [IsAffineHom u]
    (a : Spec (.of K) ⟶ Z) (h : u ≫ f = p ≫ a) (L : Line.Bundles.LineBundle Z)
    (hL : (L.pullback f).IsAmple) : IsIso p :=
  Proper.AmpleTriviality.properPointed_trivialAmple_isIso p x hx
    ((hL.pullback_of_isAffineHom u).of_iso (contractedBundlePullbackIso p f u a h L))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ContractedAmplePullbacks

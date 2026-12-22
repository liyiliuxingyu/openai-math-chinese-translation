import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PowerEmbedding.GraphBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.GraphBundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 图像上扭转丛的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.GraphTwistingBaseChange

noncomputable section

/-! 在由典范极化丛的外张量幂给出的嵌入中，每个经过基变换的图像都具有预期的实际张量积丛。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory
universe u

variable {S T : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
variable (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)
variable (E : Power.ProjectiveEmbeddings.PowerProjectiveEmbedding (Graph.ExternalTensorBundle.externalTensorBundle A.graphBundle B.graphBundle)
  (A.abelian.scheme ⊗ B.abelian.scheme).hom) (f : T ⟶ S)

def polarizedGraphTwistingBundleIso
    (p : (A.pullback f).abelian.scheme ⟶ (B.pullback f).abelian.scheme) :
    ((RelativeProjective.TwistingBundle.relativeProjectiveTwistingBundle T E.dimension).pullback
      (MorphismGraphFamilies.familyGraph p ≫ RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding f
        (E.relativeMorphism A.graphBundle B.graphBundle)).left).sheaf ≅
      (((A.pullback f).graphBundle.tensor ((B.pullback f).graphBundle.pullback p.left)).tensorPower E.degree).sheaf :=
  E.graphTwistingBundle_baseChangeIso A.graphBundle B.graphBundle f p ≪≫
    (TensorPower.Maps.tensorPowerFunctor _ E.degree).mapIso (Tensor.Bifunctor.tensorModuleMapIso
      (A.graphBundle_baseChangeIso f).symm
      ((Scheme.Modules.pullback p.left).mapIso (B.graphBundle_baseChangeIso f).symm))

def polarizedIsoGraphTwistingBundleIso
    (e : Moduli.Isomorphisms.LevelPreservingIso (A.pullback f) (B.pullback f)) :
    ((RelativeProjective.TwistingBundle.relativeProjectiveTwistingBundle T E.dimension).pullback
      (MorphismGraphFamilies.familyGraph e.abelian.hom ≫ RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding f
        (E.relativeMorphism A.graphBundle B.graphBundle)).left).sheaf ≅
      (((A.pullback f).graphBundle.tensor (A.pullback f).graphBundle).tensorPower E.degree).sheaf :=
  polarizedGraphTwistingBundleIso A B E f e.abelian.hom ≪≫
    (TensorPower.Maps.tensorPowerFunctor _ E.degree).mapIso (Tensor.Bifunctor.tensorModuleMapIso (Iso.refl _) e.graphBundleIso)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.GraphTwistingBaseChange

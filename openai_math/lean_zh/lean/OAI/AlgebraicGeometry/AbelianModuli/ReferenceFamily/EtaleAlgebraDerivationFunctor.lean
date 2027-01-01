import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleHomDerivation
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 平展代数上的导子函子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleAlgebraDerivationFunctor

noncomputable section

/-! 平展代数图表上的导子构成一个模图表，
其限制映射由平展性唯一确定并在此构造。 -/

open _root_.CategoryTheory

variable (k : Type) [CommRing k] {J : Type} [Category J]
    (F : J ⥤ CommAlgCat k)
    (hF : ∀ {i j : J} (f : i ⟶ j), (F.map f).hom.toRingHom.Etale)

def etaleAlgebraDerivationFunctor : J ⥤ ModuleCat k where
  obj i := ModuleCat.of k (Derivation k (F.obj i) (F.obj i))
  map f := ModuleCat.ofHom (EtaleHomDerivation.etaleAlgHomDerivationLinear (F.map f).hom (hF f))
  map_id i := by
    apply ModuleCat.hom_ext
    have hq : (F.map (𝟙 i)).hom = AlgHom.id k (F.obj i) :=
      congrArg (fun f : F.obj i ⟶ F.obj i => f.hom) (F.map_id i)
    have he : (AlgHom.id k (F.obj i)).toRingHom.Etale := hq ▸ hF (𝟙 i)
    exact (EtaleHomDerivation.etaleAlgHomDerivationLinear_congr _ _ (hF (𝟙 i)) he hq).trans
      (EtaleHomDerivation.etaleAlgHomDerivationLinear_id he)
  map_comp f g := by
    apply ModuleCat.hom_ext
    have hq : (F.map (f ≫ g)).hom = (F.map g).hom.comp (F.map f).hom :=
      congrArg (fun h => h.hom) (F.map_comp f g)
    have he : ((F.map g).hom.comp (F.map f).hom).toRingHom.Etale := hq ▸ hF (f ≫ g)
    exact (EtaleHomDerivation.etaleAlgHomDerivationLinear_congr _ _ (hF (f ≫ g)) he hq).trans
      (EtaleHomDerivation.etaleAlgHomDerivationLinear_comp (F.map f).hom (F.map g).hom (hF f) (hF g) he)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleAlgebraDerivationFunctor

import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.IsoImage
import Mathlib.AlgebraicGeometry.Modules.Tilde
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 模的表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ModulePresentations

noncomputable section

/-! 仿射概形上的拟凝聚模具有实际的整体表示。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

universe u

def quasicoherentSpecPresentation {R : CommRingCat.{u}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] : M.Presentation := by
  have hIso : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
  let P : (tilde (moduleSpecΓFunctor.obj M)).Presentation :=
    presentationTilde (moduleSpecΓFunctor.obj M) Set.univ (by simp) _ (Submodule.span_eq _)
  exact @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ M.fromTildeΓ hIso P

def quasicoherentAffinePresentation {X : Scheme.{u}} [IsAffine X]
    (M : X.Modules) [M.IsQuasicoherent] : M.Presentation := by
  let N := M.restrict X.isoSpec.inv
  let P : ((M.restrict X.isoSpec.inv).restrict X.isoSpec.hom).Presentation :=
    presentationRestrict X.isoSpec.hom (quasicoherentSpecPresentation N)
  let e := (LineBundle.IsoImage.restrictFunctorInverseIso X.isoSpec).app M
  exact @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom e.isIso_hom P

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ModulePresentations

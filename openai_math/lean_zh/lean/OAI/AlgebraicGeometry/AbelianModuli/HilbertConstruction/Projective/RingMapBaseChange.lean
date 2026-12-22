import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.CoefficientFunctoriality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 环映射的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.RingMapBaseChange

noncomputable section

/-! 对每个显式给出的系数环映射，标准射影空间都有典范的基变换同构。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

def polynomialProjectiveBaseChangeIso {R A : CommRingCat.{u}} (φ : R ⟶ A) (n : ℕ) :
    ProjectivePresentations.affineProjectiveSpace A n ≅ (Over.pullback (Spec.map φ)).obj (ProjectivePresentations.affineProjectiveSpace R n) :=
  Over.isoMk (CoefficientFunctoriality.polynomialProjectiveMap_isPullback φ n).isoPullback
    (CoefficientFunctoriality.polynomialProjectiveMap_isPullback φ n).isoPullback_hom_snd

theorem polynomialProjectiveBaseChangeIso_hom_fst {R A : CommRingCat.{u}} (φ : R ⟶ A) (n : ℕ) :
    (polynomialProjectiveBaseChangeIso φ n).hom.left ≫
      pullback.fst (ProjectivePresentations.affineProjectiveSpace R n).hom (Spec.map φ) = CoefficientFunctoriality.polynomialProjectiveMap φ n :=
  (CoefficientFunctoriality.polynomialProjectiveMap_isPullback φ n).isoPullback_hom_fst

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.RingMapBaseChange

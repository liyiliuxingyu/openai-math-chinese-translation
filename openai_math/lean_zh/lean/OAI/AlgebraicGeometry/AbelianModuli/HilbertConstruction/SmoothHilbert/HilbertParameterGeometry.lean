import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SmoothHilbert.QuasiProjectivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.QuasiProjectiveParameterCuts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # Hilbert 参数空间的几何 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SmoothHilbert.HilbertParameterGeometry

noncomputable section

/-! 在诺特基底上，给定的光滑 Hilbert 参数空间是诺特的，其泛族是固有、平坦且有限表示的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

instance smoothHilbertParameter_noetherian (S : Scheme.{u}) [IsNoetherian S]
    (n : ℕ) (P : Polynomial ℚ) : IsNoetherian (Parameter.smoothHilbertParameter S n P).left :=
  (QuasiProjectivity.smoothHilbertParameterQuasiProjectivePresentation S n P).noetherian

instance smoothHilbertUniversalFamily_proper (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) :
    IsProper (Parameter.smoothHilbertUniversalFamily S n P).family.scheme.hom :=
  (Parameter.smoothHilbertUniversalFamily S n P).family.proper

instance smoothHilbertUniversalFamily_flat (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) :
    Flat (Parameter.smoothHilbertUniversalFamily S n P).family.scheme.hom :=
  (Parameter.smoothHilbertUniversalFamily S n P).family.flat

instance smoothHilbertUniversalFamily_locallyFinitePresentation (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) :
    LocallyOfFinitePresentation (Parameter.smoothHilbertUniversalFamily S n P).family.scheme.hom :=
  (Parameter.smoothHilbertUniversalFamily S n P).family.locallyFinitePresentation

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SmoothHilbert.HilbertParameterGeometry

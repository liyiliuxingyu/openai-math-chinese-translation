import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EqualDimensionEtaleAlgebras
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.StandardSmooth
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 平展环同态的维数判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DimensionEtaleRingMaps

noncomputable section

/-! 用环同态表述的等维平展判据。 -/

universe u v w

theorem ringHom_etale_of_standardSmooth_equal_dimension
    {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (d : ℕ)
    (hf : f.IsStandardSmoothOfRelativeDimension d)
    (hgf : (g.comp f).IsStandardSmoothOfRelativeDimension d)
    (hg : g.FormallyUnramified) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact EqualDimensionEtaleAlgebras.etale_of_standardSmooth_equal_dimension R S T d

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DimensionEtaleRingMaps

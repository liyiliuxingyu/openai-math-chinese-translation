import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.Topology.Connected.TotallyDisconnected
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 阿廷约化环 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ArtinianReduced

/-! 若一个约化阿廷环的谱非空且连通，则它是域。 -/

universe u

theorem connected_artinian_reduced_isField (R : Type u) [CommRing R] [Nontrivial R]
    [IsArtinianRing R] [IsReduced R] [PreconnectedSpace (PrimeSpectrum R)] : IsField R := by
  have : Subsingleton (PrimeSpectrum R) := subsingleton_of_preconnected_totallyDisconnected
  exact PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp this

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ArtinianReduced

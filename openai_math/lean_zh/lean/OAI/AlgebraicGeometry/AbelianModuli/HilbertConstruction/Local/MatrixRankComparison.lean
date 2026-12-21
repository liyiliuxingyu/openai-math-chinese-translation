import OAI.AlgebraicGeometry.HilbertScheme.Presentations.CokernelSplittingEquation
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 矩阵秩的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.MatrixRankComparison

noncomputable section

/-! 对于局部环上的有限矩阵，平坦且在各个素理想处具有指定的秩，
等价于平坦且具有实际的局部模秩。
论证中显式给出了有限表示。 -/
universe u v w
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {μ : Type v} {ν : Type w} [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν]

omit [DecidableEq ν] in
theorem localMatrixCokernel_rankAtStalk_iff_finrank (F : Matrix ν μ R) (k m : ℕ) :
    (Module.Flat R ((ν → R) ⧸ (Matrix.toLin' F).range) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R)
        ((ν → R) ⧸ (Matrix.toLin' F).range) p + k = m) ↔
    (Module.Flat R ((ν → R) ⧸ (Matrix.toLin' F).range) ∧
      Module.finrank R ((ν → R) ⧸ (Matrix.toLin' F).range) + k = m) := by
  have : Module.FinitePresentation R ((ν → R) ⧸ (Matrix.toLin' F).range) :=
    Module.finitePresentation_of_free_of_surjective (Matrix.toLin' F).range.mkQ
      (Matrix.toLin' F).range.mkQ_surjective (by
        rw [Submodule.ker_mkQ]
        exact Submodule.fg_range (Matrix.toLin' F))
  constructor
  · rintro ⟨hflat, hrank⟩
    let := hflat
    have : Module.Free R ((ν → R) ⧸ (Matrix.toLin' F).range) := Module.free_of_flat_of_isLocalRing
    exact ⟨hflat, by simpa only [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] using hrank (IsLocalRing.closedPoint R)⟩
  · rintro ⟨hflat, hrank⟩
    let := hflat
    have : Module.Free R ((ν → R) ⧸ (Matrix.toLin' F).range) := Module.free_of_flat_of_isLocalRing
    exact ⟨hflat, fun p => by simpa only [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] using hrank⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.MatrixRankComparison
